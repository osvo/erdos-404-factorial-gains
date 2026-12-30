import JetOrd00
import JetOrd01
import JetOrd02
import JetOrd03
import JetOrd04
import JetOrd05
import JetOrd06
import JetOrd07
import JetOrd08
import JetOrd09
import JetOrd10
import JetOrd11
import JetOrd12
import JetOrd13
import JetOrd14
import JetOrd15
import JetOrd16
import JetOrd17
import JetExceptional

namespace Factor404

set_option maxRecDepth 10000

def ordinaryCases : List Nat :=
  (List.range 729).filter (fun x => x % 9 == 0 && (x + 9) % 27 != 0)

theorem ordinaryCases_complete :
    ordinaryCases = [0, 9, 27, 36, 54, 63, 81, 90, 108, 117, 135, 144, 162, 171, 189, 198, 216, 225, 243, 252, 270, 279, 297, 306, 324, 333, 351, 360, 378, 387, 405, 414, 432, 441, 459, 468, 486, 495, 513, 522, 540, 549, 567, 576, 594, 603, 621, 630, 648, 657, 675, 684, 702, 711] := by decide

-- The theorem list contains one checked witness for every ordinary case.
def witnesses : List (Nat × Nat) := [
  (0, 9),
  (9, 45),
  (27, 63),
  (36, 18),
  (54, 36),
  (63, 72),
  (81, 9),
  (90, 45),
  (108, 63),
  (117, 18),
  (135, 36),
  (144, 72),
  (162, 9),
  (171, 45),
  (189, 63),
  (198, 18),
  (216, 36),
  (225, 72),
  (243, 9),
  (252, 45),
  (270, 63),
  (279, 18),
  (297, 36),
  (306, 72),
  (324, 9),
  (333, 45),
  (351, 63),
  (360, 18),
  (378, 36),
  (387, 72),
  (405, 9),
  (414, 45),
  (432, 63),
  (441, 18),
  (459, 36),
  (468, 72),
  (486, 9),
  (495, 45),
  (513, 63),
  (522, 18),
  (540, 36),
  (549, 72),
  (567, 9),
  (576, 45),
  (594, 63),
  (603, 18),
  (621, 36),
  (630, 72),
  (648, 9),
  (657, 45),
  (675, 63),
  (684, 18),
  (702, 36),
  (711, 72)]

theorem witnesses_complete : witnesses.map Prod.fst = ordinaryCases := by decide

theorem witnesses_valid :
    witnesses.all (fun xe => ordinaryValid xe.1 xe.2) = true := by
  simp [witnesses, ordinary_0, ordinary_9, ordinary_27, ordinary_36, ordinary_54, ordinary_63, ordinary_81, ordinary_90, ordinary_108, ordinary_117, ordinary_135, ordinary_144, ordinary_162, ordinary_171, ordinary_189, ordinary_198, ordinary_216, ordinary_225, ordinary_243, ordinary_252, ordinary_270, ordinary_279, ordinary_297, ordinary_306, ordinary_324, ordinary_333, ordinary_351, ordinary_360, ordinary_378, ordinary_387, ordinary_405, ordinary_414, ordinary_432, ordinary_441, ordinary_459, ordinary_468, ordinary_486, ordinary_495, ordinary_513, ordinary_522, ordinary_540, ordinary_549, ordinary_567, ordinary_576, ordinary_594, ordinary_603, ordinary_621, ordinary_630, ordinary_648, ordinary_657, ordinary_675, ordinary_684, ordinary_702, ordinary_711]

end Factor404
