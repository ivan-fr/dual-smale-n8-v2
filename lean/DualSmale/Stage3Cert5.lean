import DualSmale.PureKernel
import DualSmale.Stage3Cert5_0
import DualSmale.Stage3Cert5_1

namespace DualSmale

private def stage3Tree5_g0 : TwoVarTree := .splitX2 stage3Tree5_0 stage3Tree5_1
private theorem stage3_cert_5_g0 : checkTwoVarTree (-442368) (897024) (458752) (151552) (-442368) (897024) (458752) (151552) false stage3Tree5_g0 = true := combine_splitX2 (by decide) stage3_cert_5_0 stage3_cert_5_1
def stage3Tree5 : TwoVarTree := stage3Tree5_g0
theorem stage3_cert_5 : checkTwoVarTree (-442368) (897024) (458752) (151552) (-442368) (897024) (458752) (151552) false stage3Tree5 = true := stage3_cert_5_g0

end DualSmale
