import DualSmale.PureKernel
import DualSmale.Stage3Cert15_0
import DualSmale.Stage3Cert15_1
import DualSmale.Stage3Cert15_2
import DualSmale.Stage3Cert15_3
import DualSmale.Stage3Cert15_4
import DualSmale.Stage3Cert15_5

namespace DualSmale

private def stage3Tree15_g0 : TwoVarTree := .splitX2 stage3Tree15_0 stage3Tree15_1
private theorem stage3_cert_15_g0 : checkTwoVarTree (245760) (897024) (229376) (151552) (245760) (897024) (229376) (151552) false stage3Tree15_g0 = true := combine_splitX2 (by decide) stage3_cert_15_0 stage3_cert_15_1
private def stage3Tree15_g1 : TwoVarTree := .splitX2 stage3Tree15_2 stage3Tree15_3
private theorem stage3_cert_15_g1 : checkTwoVarTree (245760) (897024) (229376) (151552) (704512) (897024) (229376) (151552) false stage3Tree15_g1 = true := combine_splitX2 (by decide) stage3_cert_15_2 stage3_cert_15_3
private def stage3Tree15_g2 : TwoVarTree := .splitX3 stage3Tree15_g0 stage3Tree15_g1
private theorem stage3_cert_15_g2 : checkTwoVarTree (245760) (897024) (229376) (151552) (475136) (897024) (458752) (151552) false stage3Tree15_g2 = true := combine_splitX3 (by decide) stage3_cert_15_g0 stage3_cert_15_g1
private def stage3Tree15_g3 : TwoVarTree := .splitX3 stage3Tree15_4 stage3Tree15_5
private theorem stage3_cert_15_g3 : checkTwoVarTree (704512) (897024) (229376) (151552) (475136) (897024) (458752) (151552) false stage3Tree15_g3 = true := combine_splitX3 (by decide) stage3_cert_15_4 stage3_cert_15_5
private def stage3Tree15_g4 : TwoVarTree := .splitX2 stage3Tree15_g2 stage3Tree15_g3
private theorem stage3_cert_15_g4 : checkTwoVarTree (475136) (897024) (458752) (151552) (475136) (897024) (458752) (151552) false stage3Tree15_g4 = true := combine_splitX2 (by decide) stage3_cert_15_g2 stage3_cert_15_g3
def stage3Tree15 : TwoVarTree := stage3Tree15_g4
theorem stage3_cert_15 : checkTwoVarTree (475136) (897024) (458752) (151552) (475136) (897024) (458752) (151552) false stage3Tree15 = true := stage3_cert_15_g4

end DualSmale
