import DualSmale.PureKernel
import DualSmale.Stage3Cert7_0
import DualSmale.Stage3Cert7_1
import DualSmale.Stage3Cert7_2
import DualSmale.Stage3Cert7_3

namespace DualSmale

private def stage3Tree7_g0 : TwoVarTree := .splitX2 stage3Tree7_1 stage3Tree7_2
private theorem stage3_cert_7_g0 : checkTwoVarTree (-212992) (897024) (229376) (151552) (245760) (897024) (229376) (151552) false stage3Tree7_g0 = true := combine_splitX2 (by decide) stage3_cert_7_1 stage3_cert_7_2
private def stage3Tree7_g1 : TwoVarTree := .splitX3 stage3Tree7_g0 stage3Tree7_3
private theorem stage3_cert_7_g1 : checkTwoVarTree (-212992) (897024) (229376) (151552) (475136) (897024) (458752) (151552) false stage3Tree7_g1 = true := combine_splitX3 (by decide) stage3_cert_7_g0 stage3_cert_7_3
private def stage3Tree7_g2 : TwoVarTree := .splitX2 stage3Tree7_0 stage3Tree7_g1
private theorem stage3_cert_7_g2 : checkTwoVarTree (-442368) (897024) (458752) (151552) (475136) (897024) (458752) (151552) false stage3Tree7_g2 = true := combine_splitX2 (by decide) stage3_cert_7_0 stage3_cert_7_g1
def stage3Tree7 : TwoVarTree := stage3Tree7_g2
theorem stage3_cert_7 : checkTwoVarTree (-442368) (897024) (458752) (151552) (475136) (897024) (458752) (151552) false stage3Tree7 = true := stage3_cert_7_g2

end DualSmale
