import JetDefs

namespace Factor404

set_option maxRecDepth 10000

theorem ordinary_0 : ordinaryValid 0 9 = true := by decide
theorem ordinary_9 : ordinaryValid 9 45 = true := by decide
theorem ordinary_27 : ordinaryValid 27 63 = true := by decide

end Factor404
