import DualSmale.PureKernel

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace DualSmale

private def stage3Tree11_1_t0 : TwoVarTree := .r1bCut
private theorem stage3Tree11_1_c0 : checkTwoVarTree (589824) (518144) (114688) (75776) (131072) (897024) (114688) (151552) false stage3Tree11_1_t0 = true := by decide +kernel
private def stage3Tree11_1_t1 : TwoVarTree := (.splitX2 .r1bCut (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem stage3Tree11_1_c1 : checkTwoVarTree (589824) (669696) (114688) (75776) (131072) (821248) (114688) (75776) false stage3Tree11_1_t1 = true := by decide +kernel
private def stage3Tree11_1_t2 : TwoVarTree := .r1bCut
private theorem stage3Tree11_1_c2 : checkTwoVarTree (532480) (669696) (57344) (75776) (131072) (972800) (114688) (75776) false stage3Tree11_1_t2 = true := by decide +kernel
private def stage3Tree11_1_t3 : TwoVarTree := (.splitY3 (.splitX2 .r1bCut (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .r1bCut (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 2)))) .ordCut)
private theorem stage3Tree11_1_c3 : checkTwoVarTree (647168) (631808) (57344) (37888) (73728) (972800) (57344) (75776) false stage3Tree11_1_t3 = true := by decide +kernel
private def stage3Tree11_1_t4 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 .r1bCut (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 2)) (.splitY2 .r1bCut (.splitY3 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 1) (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 2)))) (.splitX3 (.leaf ⟨8,0⟩ ⟨5,-7⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2))))
private theorem stage3Tree11_1_c4 : checkTwoVarTree (647168) (707584) (57344) (37888) (73728) (934912) (57344) (37888) false stage3Tree11_1_t4 = true := by decide +kernel
private def stage3Tree11_1_t5 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 .ordCut (.splitY3 (.splitX2 .ordCut (.splitX3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 3))) .ordCut)) (.splitY2 .ordCut (.splitY3 (.splitX2 .ordCut (.splitX3 (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)) (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)))) .ordCut))) (.splitX3 (.splitY2 (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨5,-7⟩ ⟨0,0⟩ 3) (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1))) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2)) .ordCut) (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)) (.splitX2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.splitY3 (.splitX2 (.splitX3 (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)) (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2))) .ordCut) (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)) (.splitX2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2))))))
private theorem stage3Tree11_1_c5 : checkTwoVarTree (647168) (707584) (57344) (37888) (73728) (1010688) (57344) (37888) false stage3Tree11_1_t5 = true := by decide +kernel
private def stage3Tree11_1_t6 : TwoVarTree := .splitY3 stage3Tree11_1_t4 stage3Tree11_1_t5
private theorem stage3Tree11_1_c6 : checkTwoVarTree (647168) (707584) (57344) (37888) (73728) (972800) (57344) (75776) false stage3Tree11_1_t6 = true := combine_splitY3 (by decide) stage3Tree11_1_c4 stage3Tree11_1_c5
private def stage3Tree11_1_t7 : TwoVarTree := .splitY2 stage3Tree11_1_t3 stage3Tree11_1_t6
private theorem stage3Tree11_1_c7 : checkTwoVarTree (647168) (669696) (57344) (75776) (73728) (972800) (57344) (75776) false stage3Tree11_1_t7 = true := combine_splitY2 (by decide) stage3Tree11_1_c3 stage3Tree11_1_c6
private def stage3Tree11_1_t8 : TwoVarTree := (.splitY3 (.splitX2 .r1bCut (.splitX3 (.splitY2 .r1bCut (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 3))) (.splitY2 .r1bCut (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .ordCut (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 2)))))) .ordCut)
private theorem stage3Tree11_1_c8 : checkTwoVarTree (647168) (631808) (57344) (37888) (188416) (972800) (57344) (75776) false stage3Tree11_1_t8 = true := by decide +kernel
private def stage3Tree11_1_t9 : TwoVarTree := (.splitX3 (.splitY2 .r1bCut (.splitY3 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2)))) (.splitY2 .r1bCut (.splitY3 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 1) (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,-8⟩ 3) (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨2,-1⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨4,-2⟩ 2)))))))
private theorem stage3Tree11_1_c9 : checkTwoVarTree (618496) (707584) (28672) (37888) (188416) (934912) (57344) (37888) false stage3Tree11_1_t9 = true := by decide +kernel
private def stage3Tree11_1_t10 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 1) (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 2)) (.leaf ⟨8,0⟩ ⟨5,-7⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 1) (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨1,-8⟩ 2)) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)))))
private theorem stage3Tree11_1_c10 : checkTwoVarTree (675840) (707584) (28672) (37888) (188416) (934912) (57344) (37888) false stage3Tree11_1_t10 = true := by decide +kernel
private def stage3Tree11_1_t11 : TwoVarTree := .splitX2 stage3Tree11_1_t9 stage3Tree11_1_t10
private theorem stage3Tree11_1_c11 : checkTwoVarTree (647168) (707584) (57344) (37888) (188416) (934912) (57344) (37888) false stage3Tree11_1_t11 = true := combine_splitX2 (by decide) stage3Tree11_1_c9 stage3Tree11_1_c10
private def stage3Tree11_1_t12 : TwoVarTree := (.splitX3 (.splitY2 .ordCut (.splitY3 (.splitX2 .ordCut (.splitX3 (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)) (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨2,-1⟩ 3)))) .ordCut)) .ordCut)
private theorem stage3Tree11_1_c12 : checkTwoVarTree (618496) (707584) (28672) (37888) (188416) (1010688) (57344) (37888) false stage3Tree11_1_t12 = true := by decide +kernel
private def stage3Tree11_1_t13 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 .ordCut (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)) (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)))) .ordCut) (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨2,-1⟩ 2))) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)) (.splitX2 .ordCut (.splitX3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨2,-1⟩ 3))))) (.splitY2 (.splitY3 (.splitX2 .ordCut (.splitX3 (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2)) (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨2,-1⟩ 3)))) .ordCut) (.splitY3 (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨3,-2⟩ 3)) (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2))) .ordCut)))
private theorem stage3Tree11_1_c13 : checkTwoVarTree (675840) (707584) (28672) (37888) (188416) (1010688) (57344) (37888) false stage3Tree11_1_t13 = true := by decide +kernel
private def stage3Tree11_1_t14 : TwoVarTree := .splitX2 stage3Tree11_1_t12 stage3Tree11_1_t13
private theorem stage3Tree11_1_c14 : checkTwoVarTree (647168) (707584) (57344) (37888) (188416) (1010688) (57344) (37888) false stage3Tree11_1_t14 = true := combine_splitX2 (by decide) stage3Tree11_1_c12 stage3Tree11_1_c13
private def stage3Tree11_1_t15 : TwoVarTree := .splitY3 stage3Tree11_1_t11 stage3Tree11_1_t14
private theorem stage3Tree11_1_c15 : checkTwoVarTree (647168) (707584) (57344) (37888) (188416) (972800) (57344) (75776) false stage3Tree11_1_t15 = true := combine_splitY3 (by decide) stage3Tree11_1_c11 stage3Tree11_1_c14
private def stage3Tree11_1_t16 : TwoVarTree := .splitY2 stage3Tree11_1_t8 stage3Tree11_1_t15
private theorem stage3Tree11_1_c16 : checkTwoVarTree (647168) (669696) (57344) (75776) (188416) (972800) (57344) (75776) false stage3Tree11_1_t16 = true := combine_splitY2 (by decide) stage3Tree11_1_c8 stage3Tree11_1_c15
private def stage3Tree11_1_t17 : TwoVarTree := .splitX3 stage3Tree11_1_t7 stage3Tree11_1_t16
private theorem stage3Tree11_1_c17 : checkTwoVarTree (647168) (669696) (57344) (75776) (131072) (972800) (114688) (75776) false stage3Tree11_1_t17 = true := combine_splitX3 (by decide) stage3Tree11_1_c7 stage3Tree11_1_c16
private def stage3Tree11_1_t18 : TwoVarTree := .splitX2 stage3Tree11_1_t2 stage3Tree11_1_t17
private theorem stage3Tree11_1_c18 : checkTwoVarTree (589824) (669696) (114688) (75776) (131072) (972800) (114688) (75776) false stage3Tree11_1_t18 = true := combine_splitX2 (by decide) stage3Tree11_1_c2 stage3Tree11_1_c17
private def stage3Tree11_1_t19 : TwoVarTree := .splitY3 stage3Tree11_1_t1 stage3Tree11_1_t18
private theorem stage3Tree11_1_c19 : checkTwoVarTree (589824) (669696) (114688) (75776) (131072) (897024) (114688) (151552) false stage3Tree11_1_t19 = true := combine_splitY3 (by decide) stage3Tree11_1_c1 stage3Tree11_1_c18
private def stage3Tree11_1_t20 : TwoVarTree := .splitY2 stage3Tree11_1_t0 stage3Tree11_1_t19
private theorem stage3Tree11_1_c20 : checkTwoVarTree (589824) (593920) (114688) (151552) (131072) (897024) (114688) (151552) false stage3Tree11_1_t20 = true := combine_splitY2 (by decide) stage3Tree11_1_c0 stage3Tree11_1_c19
private def stage3Tree11_1_t21 : TwoVarTree := .r1bCut
private theorem stage3Tree11_1_c21 : checkTwoVarTree (589824) (518144) (114688) (75776) (360448) (897024) (114688) (151552) false stage3Tree11_1_t21 = true := by decide +kernel
private def stage3Tree11_1_t22 : TwoVarTree := .r1bCut
private theorem stage3Tree11_1_c22 : checkTwoVarTree (532480) (669696) (57344) (75776) (360448) (821248) (114688) (75776) false stage3Tree11_1_t22 = true := by decide +kernel
private def stage3Tree11_1_t23 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .r1bCut (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 1))) (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 2))))
private theorem stage3Tree11_1_c23 : checkTwoVarTree (647168) (669696) (57344) (75776) (303104) (821248) (57344) (75776) false stage3Tree11_1_t23 = true := by decide +kernel
private def stage3Tree11_1_t24 : TwoVarTree := (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .r1bCut (.splitX3 (.splitY2 .r1bCut (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 3)) (.splitY2 .r1bCut (.splitY3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨3,-7⟩ 1) (.splitX2 .ordCut (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨3,-7⟩ 3)))))))
private theorem stage3Tree11_1_c24 : checkTwoVarTree (647168) (631808) (57344) (37888) (417792) (821248) (57344) (75776) false stage3Tree11_1_t24 = true := by decide +kernel
private def stage3Tree11_1_t25 : TwoVarTree := (.leaf ⟨8,0⟩ ⟨2,-3⟩ ⟨0,0⟩ 2)
private theorem stage3Tree11_1_c25 : checkTwoVarTree (647168) (707584) (57344) (37888) (417792) (783360) (57344) (37888) false stage3Tree11_1_t25 = true := by decide +kernel
private def stage3Tree11_1_t26 : TwoVarTree := (.splitX3 (.splitY2 .r1bCut (.splitY3 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 3) (.leaf ⟨8,0⟩ ⟨5,-7⟩ ⟨0,0⟩ 2)))) (.splitY2 .r1bCut (.splitY3 (.leaf ⟨8,0⟩ ⟨5,-7⟩ ⟨0,0⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨3,-7⟩ 2) (.splitY2 .ordCut (.splitY3 (.leaf ⟨0,0⟩ ⟨0,0⟩ ⟨8,0⟩ 1) .ordCut))) (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨3,-7⟩ 3) (.splitY2 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨2,-8⟩ 2) (.splitY3 (.leaf ⟨0,0⟩ ⟨0,0⟩ ⟨8,0⟩ 1) (.leaf ⟨0,0⟩ ⟨0,0⟩ ⟨8,0⟩ 1))))))))
private theorem stage3Tree11_1_c26 : checkTwoVarTree (618496) (707584) (28672) (37888) (417792) (859136) (57344) (37888) false stage3Tree11_1_t26 = true := by decide +kernel
private def stage3Tree11_1_t27 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 1) (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨3,-7⟩ 2) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨2,-8⟩ 2)) (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨3,-7⟩ 2) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨2,-8⟩ 3)))) (.splitY3 (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 1) (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨2,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨8,-2⟩ 2))) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 3)))))
private theorem stage3Tree11_1_c27 : checkTwoVarTree (675840) (707584) (28672) (37888) (417792) (859136) (57344) (37888) false stage3Tree11_1_t27 = true := by decide +kernel
private def stage3Tree11_1_t28 : TwoVarTree := .splitX2 stage3Tree11_1_t26 stage3Tree11_1_t27
private theorem stage3Tree11_1_c28 : checkTwoVarTree (647168) (707584) (57344) (37888) (417792) (859136) (57344) (37888) false stage3Tree11_1_t28 = true := combine_splitX2 (by decide) stage3Tree11_1_c26 stage3Tree11_1_c27
private def stage3Tree11_1_t29 : TwoVarTree := .splitY3 stage3Tree11_1_t25 stage3Tree11_1_t28
private theorem stage3Tree11_1_c29 : checkTwoVarTree (647168) (707584) (57344) (37888) (417792) (821248) (57344) (75776) false stage3Tree11_1_t29 = true := combine_splitY3 (by decide) stage3Tree11_1_c25 stage3Tree11_1_c28
private def stage3Tree11_1_t30 : TwoVarTree := .splitY2 stage3Tree11_1_t24 stage3Tree11_1_t29
private theorem stage3Tree11_1_c30 : checkTwoVarTree (647168) (669696) (57344) (75776) (417792) (821248) (57344) (75776) false stage3Tree11_1_t30 = true := combine_splitY2 (by decide) stage3Tree11_1_c24 stage3Tree11_1_c29
private def stage3Tree11_1_t31 : TwoVarTree := .splitX3 stage3Tree11_1_t23 stage3Tree11_1_t30
private theorem stage3Tree11_1_c31 : checkTwoVarTree (647168) (669696) (57344) (75776) (360448) (821248) (114688) (75776) false stage3Tree11_1_t31 = true := combine_splitX3 (by decide) stage3Tree11_1_c23 stage3Tree11_1_c30
private def stage3Tree11_1_t32 : TwoVarTree := .splitX2 stage3Tree11_1_t22 stage3Tree11_1_t31
private theorem stage3Tree11_1_c32 : checkTwoVarTree (589824) (669696) (114688) (75776) (360448) (821248) (114688) (75776) false stage3Tree11_1_t32 = true := combine_splitX2 (by decide) stage3Tree11_1_c22 stage3Tree11_1_c31
private def stage3Tree11_1_t33 : TwoVarTree := .r1bCut
private theorem stage3Tree11_1_c33 : checkTwoVarTree (532480) (669696) (57344) (75776) (360448) (972800) (114688) (75776) false stage3Tree11_1_t33 = true := by decide +kernel
private def stage3Tree11_1_t34 : TwoVarTree := (.splitY3 (.splitX2 .r1bCut (.splitX3 (.splitY2 .r1bCut (.splitY3 (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 2) (.splitX2 .ordCut (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨1,-8⟩ 3) .ordCut)))) (.splitY2 .ordCut (.splitY3 (.splitX2 .r1bCut (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨2,-8⟩ 3)) .ordCut)))) .ordCut)
private theorem stage3Tree11_1_c34 : checkTwoVarTree (647168) (631808) (57344) (37888) (303104) (972800) (57344) (75776) false stage3Tree11_1_t34 = true := by decide +kernel
private def stage3Tree11_1_t35 : TwoVarTree := (.splitX3 (.splitY2 .r1bCut (.splitY3 (.leaf ⟨8,0⟩ ⟨4,-7⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.splitY2 .ordCut (.splitY3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 1) .ordCut)) .ordCut) (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 2) .ordCut) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)) (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 3)))))) (.splitY2 .r1bCut (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨2,-8⟩ 2) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨2,-8⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨8,-3⟩ 1)))) (.splitX2 .ordCut (.splitX3 (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 2)) .ordCut)))))
private theorem stage3Tree11_1_c35 : checkTwoVarTree (618496) (707584) (28672) (37888) (303104) (934912) (57344) (37888) false stage3Tree11_1_t35 = true := by decide +kernel
private def stage3Tree11_1_t36 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨1,-8⟩ 3) (.splitY2 .ordCut (.splitY3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-4⟩ 2) .ordCut))) (.splitX3 (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨2,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1))))) (.splitY3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨4,-2⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 2))) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1))))
private theorem stage3Tree11_1_c36 : checkTwoVarTree (675840) (707584) (28672) (37888) (274432) (934912) (28672) (37888) false stage3Tree11_1_t36 = true := by decide +kernel
private def stage3Tree11_1_t37 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨8,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 2)) (.splitX2 .ordCut (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-4⟩ 2) .ordCut) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 3)) (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 3))))) (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 2))) (.splitX3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 2)))))
private theorem stage3Tree11_1_c37 : checkTwoVarTree (675840) (707584) (28672) (37888) (331776) (934912) (28672) (37888) false stage3Tree11_1_t37 = true := by decide +kernel
private def stage3Tree11_1_t38 : TwoVarTree := .splitX3 stage3Tree11_1_t36 stage3Tree11_1_t37
private theorem stage3Tree11_1_c38 : checkTwoVarTree (675840) (707584) (28672) (37888) (303104) (934912) (57344) (37888) false stage3Tree11_1_t38 = true := combine_splitX3 (by decide) stage3Tree11_1_c36 stage3Tree11_1_c37
private def stage3Tree11_1_t39 : TwoVarTree := .splitX2 stage3Tree11_1_t35 stage3Tree11_1_t38
private theorem stage3Tree11_1_c39 : checkTwoVarTree (647168) (707584) (57344) (37888) (303104) (934912) (57344) (37888) false stage3Tree11_1_t39 = true := combine_splitX2 (by decide) stage3Tree11_1_c35 stage3Tree11_1_c38
private def stage3Tree11_1_t40 : TwoVarTree := (.splitX2 .ordCut (.splitX3 (.splitY2 .ordCut (.splitY3 (.splitX2 (.splitX3 (.splitY2 .ordCut (.splitY3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨5,-3⟩ 1) .ordCut)) .ordCut) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨5,-3⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-4⟩ 3)))) .ordCut)) (.splitY2 .ordCut (.splitY3 (.splitX2 .ordCut (.splitX3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 3) .ordCut)) .outC3))))
private theorem stage3Tree11_1_c40 : checkTwoVarTree (647168) (707584) (57344) (37888) (303104) (1010688) (57344) (37888) false stage3Tree11_1_t40 = true := by decide +kernel
private def stage3Tree11_1_t41 : TwoVarTree := .splitY3 stage3Tree11_1_t39 stage3Tree11_1_t40
private theorem stage3Tree11_1_c41 : checkTwoVarTree (647168) (707584) (57344) (37888) (303104) (972800) (57344) (75776) false stage3Tree11_1_t41 = true := combine_splitY3 (by decide) stage3Tree11_1_c39 stage3Tree11_1_c40
private def stage3Tree11_1_t42 : TwoVarTree := .splitY2 stage3Tree11_1_t34 stage3Tree11_1_t41
private theorem stage3Tree11_1_c42 : checkTwoVarTree (647168) (669696) (57344) (75776) (303104) (972800) (57344) (75776) false stage3Tree11_1_t42 = true := combine_splitY2 (by decide) stage3Tree11_1_c34 stage3Tree11_1_c41
private def stage3Tree11_1_t43 : TwoVarTree := (.splitY3 (.splitX2 .ordCut (.splitX3 (.splitY2 .ordCut (.splitY3 (.splitX2 .ordCut (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨2,-8⟩ 2) .ordCut)) .ordCut)) .ordCut)) .ordCut)
private theorem stage3Tree11_1_c43 : checkTwoVarTree (647168) (631808) (57344) (37888) (417792) (972800) (57344) (75776) false stage3Tree11_1_t43 = true := by decide +kernel
private def stage3Tree11_1_t44 : TwoVarTree := (.splitX3 (.splitY2 .ordCut (.splitY3 (.splitX2 (.splitX3 (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨0,0⟩ ⟨8,0⟩ 3)) .ordCut) (.splitX3 (.splitY2 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨2,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨8,-3⟩ 2)) (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨0,0⟩ ⟨8,0⟩ 2)))) .ordCut)) .ordCut)
private theorem stage3Tree11_1_c44 : checkTwoVarTree (618496) (707584) (28672) (37888) (417792) (934912) (57344) (37888) false stage3Tree11_1_t44 = true := by decide +kernel
private def stage3Tree11_1_t45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨2,-8⟩ 3) (.splitY2 .ordCut (.splitY3 (.leaf ⟨0,0⟩ ⟨0,0⟩ ⟨8,0⟩ 2) .ordCut))) (.splitX3 (.splitY2 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨2,-8⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨0,0⟩ ⟨8,0⟩ 3) .ordCut) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 2)))) .ordCut) (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨8,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨8,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨8,-2⟩ 2))) (.splitX3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitX3 (.splitY2 .ordCut (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 2)) .ordCut) (.splitX3 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨7,-3⟩ 2)))))
private theorem stage3Tree11_1_c45 : checkTwoVarTree (675840) (707584) (28672) (37888) (389120) (934912) (28672) (37888) false stage3Tree11_1_t45 = true := by decide +kernel
private def stage3Tree11_1_t46 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .ordCut (.splitX3 (.splitY2 .ordCut (.splitY3 (.leaf ⟨0,0⟩ ⟨0,0⟩ ⟨8,0⟩ 2) .ordCut)) .ordCut)) .ordCut) (.splitY3 (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨0,0⟩ ⟨8,0⟩ 2) (.leaf ⟨0,0⟩ ⟨0,0⟩ ⟨8,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨0,0⟩ ⟨8,0⟩ 3)) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨8,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨6,-2⟩ 1)) (.splitY2 (.leaf ⟨0,0⟩ ⟨0,0⟩ ⟨8,0⟩ 3) (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨8,-2⟩ 2)))) (.splitX2 .ordCut (.splitX3 (.leaf ⟨0,0⟩ ⟨0,0⟩ ⟨8,0⟩ 2) .ordCut))))
private theorem stage3Tree11_1_c46 : checkTwoVarTree (675840) (707584) (28672) (37888) (446464) (934912) (28672) (37888) false stage3Tree11_1_t46 = true := by decide +kernel
private def stage3Tree11_1_t47 : TwoVarTree := .splitX3 stage3Tree11_1_t45 stage3Tree11_1_t46
private theorem stage3Tree11_1_c47 : checkTwoVarTree (675840) (707584) (28672) (37888) (417792) (934912) (57344) (37888) false stage3Tree11_1_t47 = true := combine_splitX3 (by decide) stage3Tree11_1_c45 stage3Tree11_1_c46
private def stage3Tree11_1_t48 : TwoVarTree := .splitX2 stage3Tree11_1_t44 stage3Tree11_1_t47
private theorem stage3Tree11_1_c48 : checkTwoVarTree (647168) (707584) (57344) (37888) (417792) (934912) (57344) (37888) false stage3Tree11_1_t48 = true := combine_splitX2 (by decide) stage3Tree11_1_c44 stage3Tree11_1_c47
private def stage3Tree11_1_t49 : TwoVarTree := .ordCut
private theorem stage3Tree11_1_c49 : checkTwoVarTree (647168) (707584) (57344) (37888) (417792) (1010688) (57344) (37888) false stage3Tree11_1_t49 = true := by decide +kernel
private def stage3Tree11_1_t50 : TwoVarTree := .splitY3 stage3Tree11_1_t48 stage3Tree11_1_t49
private theorem stage3Tree11_1_c50 : checkTwoVarTree (647168) (707584) (57344) (37888) (417792) (972800) (57344) (75776) false stage3Tree11_1_t50 = true := combine_splitY3 (by decide) stage3Tree11_1_c48 stage3Tree11_1_c49
private def stage3Tree11_1_t51 : TwoVarTree := .splitY2 stage3Tree11_1_t43 stage3Tree11_1_t50
private theorem stage3Tree11_1_c51 : checkTwoVarTree (647168) (669696) (57344) (75776) (417792) (972800) (57344) (75776) false stage3Tree11_1_t51 = true := combine_splitY2 (by decide) stage3Tree11_1_c43 stage3Tree11_1_c50
private def stage3Tree11_1_t52 : TwoVarTree := .splitX3 stage3Tree11_1_t42 stage3Tree11_1_t51
private theorem stage3Tree11_1_c52 : checkTwoVarTree (647168) (669696) (57344) (75776) (360448) (972800) (114688) (75776) false stage3Tree11_1_t52 = true := combine_splitX3 (by decide) stage3Tree11_1_c42 stage3Tree11_1_c51
private def stage3Tree11_1_t53 : TwoVarTree := .splitX2 stage3Tree11_1_t33 stage3Tree11_1_t52
private theorem stage3Tree11_1_c53 : checkTwoVarTree (589824) (669696) (114688) (75776) (360448) (972800) (114688) (75776) false stage3Tree11_1_t53 = true := combine_splitX2 (by decide) stage3Tree11_1_c33 stage3Tree11_1_c52
private def stage3Tree11_1_t54 : TwoVarTree := .splitY3 stage3Tree11_1_t32 stage3Tree11_1_t53
private theorem stage3Tree11_1_c54 : checkTwoVarTree (589824) (669696) (114688) (75776) (360448) (897024) (114688) (151552) false stage3Tree11_1_t54 = true := combine_splitY3 (by decide) stage3Tree11_1_c32 stage3Tree11_1_c53
private def stage3Tree11_1_t55 : TwoVarTree := .splitY2 stage3Tree11_1_t21 stage3Tree11_1_t54
private theorem stage3Tree11_1_c55 : checkTwoVarTree (589824) (593920) (114688) (151552) (360448) (897024) (114688) (151552) false stage3Tree11_1_t55 = true := combine_splitY2 (by decide) stage3Tree11_1_c21 stage3Tree11_1_c54
private def stage3Tree11_1_t56 : TwoVarTree := .splitX3 stage3Tree11_1_t20 stage3Tree11_1_t55
private theorem stage3Tree11_1_c56 : checkTwoVarTree (589824) (593920) (114688) (151552) (245760) (897024) (229376) (151552) false stage3Tree11_1_t56 = true := combine_splitX3 (by decide) stage3Tree11_1_c20 stage3Tree11_1_c55
def stage3Tree11_1 : TwoVarTree := stage3Tree11_1_t56
theorem stage3_cert_11_1 : checkTwoVarTree (589824) (593920) (114688) (151552) (245760) (897024) (229376) (151552) false stage3Tree11_1 = true := stage3Tree11_1_c56

end DualSmale
