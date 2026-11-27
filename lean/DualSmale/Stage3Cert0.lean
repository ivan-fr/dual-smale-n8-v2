import DualSmale.PureKernel

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace DualSmale

private def stage3Tree0_t0 : TwoVarTree := (.splitX2 (.splitX3 (.splitX2 (.splitX3 (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY2 .r1bCut (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .r1bCut)
private theorem stage3Tree0_c0 : checkTwoVarTree (-442368) (593920) (458752) (151552) (-442368) (593920) (458752) (151552) false stage3Tree0_t0 = true := by decide +kernel
def stage3Tree0 : TwoVarTree := stage3Tree0_t0
theorem stage3_cert_0 : checkTwoVarTree (-442368) (593920) (458752) (151552) (-442368) (593920) (458752) (151552) false stage3Tree0 = true := stage3Tree0_c0

end DualSmale
