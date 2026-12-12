-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.QuantumChannels.MayerKnillInfidelityScalingTransition

set_option maxRecDepth 4096 in
theorem wishpool_solution : wishpool_target_prop := by
  with_unfolding_all exact D5.S3.Quantum.QuantumChannels.MayerKnillInfidelityScalingTransition.result
