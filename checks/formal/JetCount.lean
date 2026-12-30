import JetDefs

namespace Factor404

theorem insertSorted_perm (a : Nat) (xs : List Nat) :
    List.Perm (insertSorted a xs) (a :: xs) := by
  induction xs with
  | nil => simp [insertSorted]
  | cons b bs ih =>
      by_cases hab : a ≤ b
      · simp [insertSorted, hab]
      · simp only [insertSorted, if_neg hab]
        exact (ih.cons b).trans (List.Perm.swap a b bs)

private theorem foldInsert_perm (acc xs : List Nat) :
    List.Perm (xs.foldl (fun as x => insertSorted x as) acc) (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.reverse_cons]
      have h := ih (insertSorted x acc)
      have h' := (insertSorted_perm x acc).append_left xs.reverse
      exact h.trans (by simpa [List.append_assoc] using h')

theorem insertionSort_perm (xs : List Nat) : List.Perm (insertionSort xs) xs := by
  unfold insertionSort
  have h := foldInsert_perm [] xs
  have h' : List.Perm (xs.foldl (fun as x => insertSorted x as) []) xs.reverse := by
    simpa using h
  exact h'.trans (List.reverse_perm xs)

theorem insertSorted_pairwise (a : Nat) (xs : List Nat)
    (h : xs.Pairwise (· ≤ ·)) : (insertSorted a xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insertSorted]
  | cons b bs ih =>
      have hb : ∀ z ∈ bs, b ≤ z := by
        intro z hz
        exact List.rel_of_pairwise_cons h hz
      have hbs : bs.Pairwise (· ≤ ·) := h.of_cons
      by_cases hab : a ≤ b
      · simp only [insertSorted, if_pos hab]
        apply List.Pairwise.cons
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hab
          · exact Nat.le_trans hab (hb z hz)
        · exact h
      · simp only [insertSorted, if_neg hab]
        apply List.Pairwise.cons
        · intro z hz
          have hz' : z ∈ a :: bs := (insertSorted_perm a bs).mem_iff.mp hz
          rcases List.mem_cons.mp hz' with rfl | hz''
          · omega
          · exact hb z hz''
        · exact ih hbs

private theorem foldInsert_pairwise (acc xs : List Nat)
    (hacc : acc.Pairwise (· ≤ ·)) :
    (xs.foldl (fun as x => insertSorted x as) acc).Pairwise (· ≤ ·) := by
  induction xs generalizing acc with
  | nil => simpa using hacc
  | cons x xs ih =>
      exact ih (insertSorted x acc) (insertSorted_pairwise x acc hacc)

theorem insertionSort_pairwise (xs : List Nat) :
    (insertionSort xs).Pairwise (· ≤ ·) := by
  unfold insertionSort
  exact foldInsert_pairwise [] xs .nil

private theorem count_zero_lt_head {key head : Nat} {tail : List Nat}
    (h_lt : key < head) (h_sorted : (head :: tail).Pairwise (· ≤ ·)) :
    (head :: tail).count key = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hmem
  have hle : head ≤ key := by
    rcases List.mem_cons.mp hmem with heq | htail
    · subst key
      exact Nat.le_refl _
    · exact List.rel_of_pairwise_cons h_sorted htail
  omega

private theorem noFour_tail {a : Nat} {xs : List Nat}
    (h : noFour (a :: xs) = true) : noFour xs = true := by
  cases xs with
  | nil => rfl
  | cons b xs =>
      cases xs with
      | nil => rfl
      | cons c xs =>
          cases xs with
          | nil => rfl
          | cons d xs => exact (Bool.and_eq_true_iff.mp h).2

private theorem noThree_tail {a : Nat} {xs : List Nat}
    (h : noThree (a :: xs) = true) : noThree xs = true := by
  cases xs with
  | nil => rfl
  | cons b xs =>
      cases xs with
      | nil => rfl
      | cons c xs => exact (Bool.and_eq_true_iff.mp h).2

theorem noFour_pairwise_sound (xs : List Nat)
    (h_sorted : xs.Pairwise (· ≤ ·)) (h_check : noFour xs = true)
    (key : Nat) : xs.count key ≤ 3 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      by_cases hka : key = a
      · subst key
        cases xs with
        | nil => simp
        | cons b ys =>
            by_cases hab : a = b
            · subst b
              cases ys with
              | nil => simp
              | cons c zs =>
                  by_cases hac : a = c
                  · subst c
                    cases zs with
                    | nil => simp
                    | cons d rest =>
                        by_cases had : a = d
                        · subst d
                          simp [noFour] at h_check
                        · have hle : a ≤ d :=
                            List.rel_of_pairwise_cons h_sorted (by simp)
                          have hlt : a < d := by omega
                          have hzero : (d :: rest).count a = 0 :=
                            count_zero_lt_head hlt h_sorted.of_cons.of_cons.of_cons
                          simp [hzero]
                  · have hle : a ≤ c :=
                      List.rel_of_pairwise_cons h_sorted (by simp)
                    have hlt : a < c := by omega
                    have hzero : (c :: zs).count a = 0 :=
                      count_zero_lt_head hlt h_sorted.of_cons.of_cons
                    simp [hzero]
            · have hle : a ≤ b :=
                List.rel_of_pairwise_cons h_sorted (by simp)
              have hlt : a < b := by omega
              have hzero : (b :: ys).count a = 0 :=
                count_zero_lt_head hlt h_sorted.of_cons
              simp [hzero]
      · rw [List.count_cons_of_ne (Ne.symm hka)]
        exact ih h_sorted.of_cons (noFour_tail h_check)

theorem noThree_pairwise_sound (xs : List Nat)
    (h_sorted : xs.Pairwise (· ≤ ·)) (h_check : noThree xs = true)
    (key : Nat) : xs.count key ≤ 2 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      by_cases hka : key = a
      · subst key
        cases xs with
        | nil => simp
        | cons b ys =>
            by_cases hab : a = b
            · subst b
              cases ys with
              | nil => simp
              | cons c zs =>
                  by_cases hac : a = c
                  · subst c
                    simp [noThree] at h_check
                  · have hle : a ≤ c :=
                      List.rel_of_pairwise_cons h_sorted (by simp)
                    have hlt : a < c := by omega
                    have hzero : (c :: zs).count a = 0 :=
                      count_zero_lt_head hlt h_sorted.of_cons.of_cons
                    simp [hzero]
            · have hle : a ≤ b :=
                List.rel_of_pairwise_cons h_sorted (by simp)
              have hlt : a < b := by omega
              have hzero : (b :: ys).count a = 0 :=
                count_zero_lt_head hlt h_sorted.of_cons
              simp [hzero]
      · rw [List.count_cons_of_ne (Ne.symm hka)]
        exact ih h_sorted.of_cons (noThree_tail h_check)

theorem noFour_count_sound (keys : List Nat)
    (h : noFour (insertionSort keys) = true) (key : Nat) :
    keys.count key ≤ 3 := by
  have hc := (insertionSort_perm keys).count_eq key
  rw [← hc]
  exact noFour_pairwise_sound (insertionSort keys)
    (insertionSort_pairwise keys) h key

theorem noThree_count_sound (keys : List Nat)
    (h : noThree (insertionSort keys) = true) (key : Nat) :
    keys.count key ≤ 2 := by
  have hc := (insertionSort_perm keys).count_eq key
  rw [← hc]
  exact noThree_pairwise_sound (insertionSort keys)
    (insertionSort_pairwise keys) h key

theorem ordinaryValid_sortedCheck (x e : Nat)
    (h : ordinaryValid x e = true) : ordinarySortedCheck x e = true := by
  unfold ordinaryValid at h
  split at h
  exact (Bool.and_eq_true_iff.mp h).2

theorem ordinaryMultiplicityOfValid (x e : Nat)
    (h : ordinaryValid x e = true) (key : Nat) :
    ((List.range 512).map (ordinaryKey x e)).count key ≤ 3 :=
  noFour_count_sound _ (ordinaryValid_sortedCheck x e h) key

end Factor404
