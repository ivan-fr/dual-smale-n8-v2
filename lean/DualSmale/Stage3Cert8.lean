import DualSmale.PureKernel

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace DualSmale

private def stage3Tree8_t0 : TwoVarTree := .r1bCut
private theorem stage3Tree8_c0 : checkTwoVarTree (245760) (593920) (229376) (151552) (-442368) (593920) (458752) (151552) false stage3Tree8_t0 = true := by decide +kernel
private def stage3Tree8_t1 : TwoVarTree := (.splitX3 (.splitY2 .r1bCut (.splitY3 (.splitX2 .r1bCut (.splitX3 (.splitY2 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitX2 .r1bCut (.splitX3 (.splitY2 .ordCut (.splitY3 (.splitX2 (.splitX3 .ordCut (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .ordCut (.splitY2 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 1) (.leaf ⟨8,0⟩ ⟨3,-7⟩ ⟨0,0⟩ 1)))) .ordCut)) (.splitY2 (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .ordCut (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX2 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitX3 .ordCut (.splitY2 .r1bCut (.leaf ⟨8,0⟩ ⟨3,-7⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitY2 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 1) (.leaf ⟨8,0⟩ ⟨3,-7⟩ ⟨0,0⟩ 1)) (.splitY2 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 1) (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 1)))))))))) (.splitY2 .r1bCut (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .r1bCut (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))))
private theorem stage3Tree8_c1 : checkTwoVarTree (589824) (593920) (114688) (151552) (-671744) (593920) (229376) (151552) false stage3Tree8_t1 = true := by decide +kernel
private def stage3Tree8_t2 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨8,0⟩ ⟨5,-3⟩ ⟨0,0⟩ 1) (.splitX2 .ordCut (.leaf ⟨8,0⟩ ⟨7,-4⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨8,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 1) (.splitX2 (.splitX3 .outC3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)))) (.splitY2 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 2)))))
private theorem stage3Tree8_c2 : checkTwoVarTree (819200) (518144) (114688) (75776) (-786432) (593920) (114688) (151552) false stage3Tree8_t2 = true := by decide +kernel
private def stage3Tree8_t3 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨8,0⟩ ⟨6,-6⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨8,0⟩ ⟨5,-7⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 1))) (.splitY3 (.splitX2 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.leaf ⟨8,0⟩ ⟨6,-6⟩ ⟨0,0⟩ 1) (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 1))) (.splitX3 (.splitY2 (.leaf ⟨8,0⟩ ⟨6,-6⟩ ⟨0,0⟩ 1) .outC2) (.leaf ⟨8,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 1)))
private theorem stage3Tree8_c3 : checkTwoVarTree (819200) (669696) (114688) (75776) (-786432) (518144) (114688) (75776) false stage3Tree8_t3 = true := by decide +kernel
private def stage3Tree8_t4 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨8,0⟩ ⟨5,-7⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 1))) (.splitX2 .ordCut (.splitX3 .outC3 (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1))))) (.splitY3 (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 1)) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitX3 .outC3 (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1))) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)))) (.splitY2 (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨5,-7⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 2)) (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 1))) (.splitY3 (.splitX2 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1))))) (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨8,0⟩ ⟨6,-6⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1) .outC2)) .outC2) (.splitY2 (.leaf ⟨8,0⟩ ⟨6,-6⟩ ⟨0,0⟩ 2) .outC2)))
private theorem stage3Tree8_c4 : checkTwoVarTree (819200) (669696) (114688) (75776) (-786432) (669696) (114688) (75776) false stage3Tree8_t4 = true := by decide +kernel
private def stage3Tree8_t5 : TwoVarTree := .splitY3 stage3Tree8_t3 stage3Tree8_t4
private theorem stage3Tree8_c5 : checkTwoVarTree (819200) (669696) (114688) (75776) (-786432) (593920) (114688) (151552) false stage3Tree8_t5 = true := combine_splitY3 (by decide) stage3Tree8_c3 stage3Tree8_c4
private def stage3Tree8_t6 : TwoVarTree := .splitY2 stage3Tree8_t2 stage3Tree8_t5
private theorem stage3Tree8_c6 : checkTwoVarTree (819200) (593920) (114688) (151552) (-786432) (593920) (114688) (151552) false stage3Tree8_t6 = true := combine_splitY2 (by decide) stage3Tree8_c2 stage3Tree8_c5
private def stage3Tree8_t7 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨5,-7⟩ ⟨0,0⟩ 2)) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitY2 (.leaf ⟨8,0⟩ ⟨6,-6⟩ ⟨0,0⟩ 1) .outC2) (.leaf ⟨8,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 1)))))
private theorem stage3Tree8_c7 : checkTwoVarTree (819200) (593920) (114688) (151552) (-557056) (593920) (114688) (151552) false stage3Tree8_t7 = true := by decide +kernel
private def stage3Tree8_t8 : TwoVarTree := .splitX3 stage3Tree8_t6 stage3Tree8_t7
private theorem stage3Tree8_c8 : checkTwoVarTree (819200) (593920) (114688) (151552) (-671744) (593920) (229376) (151552) false stage3Tree8_t8 = true := combine_splitX3 (by decide) stage3Tree8_c6 stage3Tree8_c7
private def stage3Tree8_t9 : TwoVarTree := .splitX2 stage3Tree8_t1 stage3Tree8_t8
private theorem stage3Tree8_c9 : checkTwoVarTree (704512) (593920) (229376) (151552) (-671744) (593920) (229376) (151552) false stage3Tree8_t9 = true := combine_splitX2 (by decide) stage3Tree8_c1 stage3Tree8_c8
private def stage3Tree8_t10 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem stage3Tree8_c10 : checkTwoVarTree (704512) (593920) (229376) (151552) (-212992) (593920) (229376) (151552) false stage3Tree8_t10 = true := by decide +kernel
private def stage3Tree8_t11 : TwoVarTree := .splitX3 stage3Tree8_t9 stage3Tree8_t10
private theorem stage3Tree8_c11 : checkTwoVarTree (704512) (593920) (229376) (151552) (-442368) (593920) (458752) (151552) false stage3Tree8_t11 = true := combine_splitX3 (by decide) stage3Tree8_c9 stage3Tree8_c10
private def stage3Tree8_t12 : TwoVarTree := .splitX2 stage3Tree8_t0 stage3Tree8_t11
private theorem stage3Tree8_c12 : checkTwoVarTree (475136) (593920) (458752) (151552) (-442368) (593920) (458752) (151552) false stage3Tree8_t12 = true := combine_splitX2 (by decide) stage3Tree8_c0 stage3Tree8_c11
def stage3Tree8 : TwoVarTree := stage3Tree8_t12
theorem stage3_cert_8 : checkTwoVarTree (475136) (593920) (458752) (151552) (-442368) (593920) (458752) (151552) false stage3Tree8 = true := stage3Tree8_c12

end DualSmale
