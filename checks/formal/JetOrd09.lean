import JetDefs

namespace Factor404

set_option maxRecDepth 10000

theorem ordinary_360 : ordinaryValid 360 18 = true := by decide
theorem ordinary_378 : ordinaryValid 378 36 = true := by decide
theorem ordinary_387 : ordinaryValid 387 72 = true := by decide

end Factor404
