import Std

namespace Factor404

-- `eval x m` evaluates the subset indexed by the nine low bits of `m`.
-- The state is (P_i(x), P_i'(x), S_i(x), S_i'(x)).
def eval (x m : Nat) : Nat × Nat × Nat × Nat :=
  (List.range 9).foldl (fun (w, d, s, t) i =>
    let b := if m.testBit i then 1 else 0
    (w * (x + i + 1), d * (x + i + 1) + w,
     s + b * w, t + b * d)) (1, 0, 0, 0)

def data (x m : Nat) : Nat × Nat :=
  let (_, _, s, t) := eval x m
  (s, t)

def full (x : Nat) : Nat × Nat :=
  let (w, d, _, _) := eval x 0
  (w, d)

-- The `e` parameter is checked separately to satisfy
-- e * (P_9(x) / 81) = P_9'(x) (mod 81).
def ordinaryKey (x e m : Nat) : Nat :=
  let (s, t) := data x m
  81 * (s % 81) + ((t % 81 + 81 - (e * (s / 81)) % 81) % 81)

-- Once equal keys are adjacent, four equal neighbors mean a class has
-- cardinality at least four. Insertion sort computes this adjacency.
def noFour : List Nat → Bool
  | a :: b :: c :: d :: rest =>
      !(a == b && b == c && c == d) && noFour (b :: c :: d :: rest)
  | _ => true

def noThree : List Nat → Bool
  | a :: b :: c :: rest =>
      !(a == b && b == c) && noThree (b :: c :: rest)
  | _ => true

def insertSorted (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertSorted a bs

def insertionSort (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertSorted x acc) []

def ordinarySortedCheck (x e : Nat) : Bool :=
  noFour (insertionSort ((List.range 512).map (ordinaryKey x e)))

def ordinaryValid (x e : Nat) : Bool :=
  let (w, d) := full x
  w % 81 == 0 && (w / 81) % 3 != 0 &&
    (e * (w / 81)) % 81 == d % 81 && ordinarySortedCheck x e

-- For x = -9 the recurrence is over the integers; the values and
-- derivatives are reduced modulo 729 and 9 respectively.
def evalNeg (m : Nat) : Int × Int :=
  let (_, _, s, t) := (List.range 9).foldl (fun (w, d, s, t) i =>
    let b : Int := if m.testBit i then 1 else 0
    let z : Int := (i : Int) - 8
    (w * z, d * z + w, s + b * w, t + b * d))
    ((1 : Int), 0, 0, 0)
  (s, t)

def exceptionalKey (m : Nat) : Nat :=
  let (s, t) := evalNeg m
  9 * (s % 729).toNat + (t % 9).toNat

def exceptionalSortedCheck : Bool :=
  noThree (insertionSort ((List.range 512).map exceptionalKey))

end Factor404
