import DualSmale.PureKernel
import DualSmale.Stage3Cert13_0
import DualSmale.Stage3Cert13_1
import DualSmale.Stage3Cert13_2

namespace DualSmale

private def stage3Tree13_g0 : TwoVarTree := .splitX3 stage3Tree13_0 stage3Tree13_1
private theorem stage3_cert_13_g0 : checkTwoVarTree (245760) (897024) (229376) (151552) (-442368) (897024) (458752) (151552) false stage3Tree13_g0 = true := combine_splitX3 (by decide) stage3_cert_13_0 stage3_cert_13_1
private def stage3Tree13_g1 : TwoVarTree := .splitX2 stage3Tree13_g0 stage3Tree13_2
private theorem stage3_cert_13_g1 : checkTwoVarTree (475136) (897024) (458752) (151552) (-442368) (897024) (458752) (151552) false stage3Tree13_g1 = true := combine_splitX2 (by decide) stage3_cert_13_g0 stage3_cert_13_2
def stage3Tree13 : TwoVarTree := stage3Tree13_g1
theorem stage3_cert_13 : checkTwoVarTree (475136) (897024) (458752) (151552) (-442368) (897024) (458752) (151552) false stage3Tree13 = true := stage3_cert_13_g1

end DualSmale
