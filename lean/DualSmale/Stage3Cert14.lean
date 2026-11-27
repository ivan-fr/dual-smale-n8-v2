import DualSmale.PureKernel
import DualSmale.Stage3Cert14_0
import DualSmale.Stage3Cert14_1
import DualSmale.Stage3Cert14_2
import DualSmale.Stage3Cert14_3

namespace DualSmale

private def stage3Tree14_g0 : TwoVarTree := .splitX2 stage3Tree14_1 stage3Tree14_2
private theorem stage3_cert_14_g0 : checkTwoVarTree (245760) (897024) (229376) (151552) (704512) (593920) (229376) (151552) false stage3Tree14_g0 = true := combine_splitX2 (by decide) stage3_cert_14_1 stage3_cert_14_2
private def stage3Tree14_g1 : TwoVarTree := .splitX3 stage3Tree14_0 stage3Tree14_g0
private theorem stage3_cert_14_g1 : checkTwoVarTree (245760) (897024) (229376) (151552) (475136) (593920) (458752) (151552) false stage3Tree14_g1 = true := combine_splitX3 (by decide) stage3_cert_14_0 stage3_cert_14_g0
private def stage3Tree14_g2 : TwoVarTree := .splitX2 stage3Tree14_g1 stage3Tree14_3
private theorem stage3_cert_14_g2 : checkTwoVarTree (475136) (897024) (458752) (151552) (475136) (593920) (458752) (151552) false stage3Tree14_g2 = true := combine_splitX2 (by decide) stage3_cert_14_g1 stage3_cert_14_3
def stage3Tree14 : TwoVarTree := stage3Tree14_g2
theorem stage3_cert_14 : checkTwoVarTree (475136) (897024) (458752) (151552) (475136) (593920) (458752) (151552) false stage3Tree14 = true := stage3_cert_14_g2

end DualSmale
