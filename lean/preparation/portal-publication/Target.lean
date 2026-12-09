import Mathlib

open Matrix
open scoped ComplexOrder MatrixOrder

abbrev MayerKnillScaling.MatrixMap (d : ℕ) :=
  Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ

/-- Amplification of the process by the identity on an n-dimensional ancilla. -/
noncomputable def MayerKnillScaling.amplify {d : ℕ}
    (Φ : MayerKnillScaling.MatrixMap d) (n : ℕ) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ →ₗ[ℂ]
      Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ :=
  let basis := Module.Basis.tensorProduct
    (Matrix.stdBasis ℂ (Fin d) (Fin d)) (Matrix.stdBasis ℂ (Fin n) (Fin n))
  let transfer := LinearMap.toMatrix basis basis
    (TensorProduct.map Φ (LinearMap.id : MayerKnillScaling.MatrixMap n))
  let index := Equiv.prodProdProdComm (Fin d) (Fin d) (Fin n) (Fin n)
  let combinedBasis := Matrix.stdBasis ℂ (Fin d × Fin n) (Fin d × Fin n)
  Matrix.toLin combinedBasis combinedBasis (Matrix.reindex index index transfer)

def MayerKnillScaling.isCPTP {d : ℕ} (Φ : MayerKnillScaling.MatrixMap d) : Prop :=
  (∀ (n : ℕ) ⦃X : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ⦄,
    X.PosSemidef → (MayerKnillScaling.amplify Φ n X).PosSemidef) ∧
  ∀ X, Matrix.trace (Φ X) = Matrix.trace X

def MayerKnillScaling.unitInputs {d N : ℕ} (ψ : Fin N → Fin d → ℂ) : Prop :=
  ∀ k, star (ψ k) ⬝ᵥ ψ k = 1

def MayerKnillScaling.spanningInputs {d N : ℕ} (ψ : Fin N → Fin d → ℂ) : Prop :=
  Submodule.span ℂ (Set.range ψ) = ⊤

def MayerKnillScaling.connectedInputs {d N : ℕ} (ψ : Fin N → Fin d → ℂ) : Prop :=
  ∀ i j, Relation.EqvGen (fun a b => star (ψ a) ⬝ᵥ ψ b ≠ 0) i j

noncomputable def MayerKnillScaling.projector {d : ℕ} (v : Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec v (star v)

noncomputable def MayerKnillScaling.survivalFidelity {d : ℕ}
    (Φ : MayerKnillScaling.MatrixMap d) (v : Fin d → ℂ) : ℝ :=
  (star v ⬝ᵥ (Φ (MayerKnillScaling.projector v) *ᵥ v)).re

def MayerKnillScaling.admissibleAt {d N : ℕ} (ψ : Fin N → Fin d → ℂ)
    (ε : ℝ) (Φ : MayerKnillScaling.MatrixMap d) : Prop :=
  MayerKnillScaling.isCPTP Φ ∧
    ∀ k, 1 - ε ≤ MayerKnillScaling.survivalFidelity Φ (ψ k)

/-- Unnormalized Choi matrix in output-first coordinates. -/
noncomputable def MayerKnillScaling.choiMatrix {d : ℕ} (Φ : MayerKnillScaling.MatrixMap d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun (a, i) (b, j) => Φ (Matrix.single i j 1) a b

noncomputable def MayerKnillScaling.entangledVector (d : ℕ) (ij : Fin d × Fin d) : ℂ :=
  if ij.1 = ij.2 then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) else 0

noncomputable def MayerKnillScaling.processFidelity {d : ℕ}
    (Φ : MayerKnillScaling.MatrixMap d) : ℝ :=
  let Ω := MayerKnillScaling.entangledVector d
  (star Ω ⬝ᵥ (MayerKnillScaling.choiMatrix Φ *ᵥ Ω)).re / d

noncomputable def MayerKnillScaling.worstInfidelity {d N : ℕ}
    (ψ : Fin N → Fin d → ℂ) (ε : ℝ) : ℝ :=
  1 - sInf {x : ℝ | ∃ Φ, MayerKnillScaling.admissibleAt ψ ε Φ ∧
    x = MayerKnillScaling.processFidelity Φ}

def MayerKnillScaling.obstructionSpace {d N : ℕ} (ψ : Fin N → Fin d → ℂ) :
    Set (Matrix (Fin d) (Fin d) ℂ) :=
  {A | ∀ k, (1 - MayerKnillScaling.projector (ψ k)) *ᵥ (A *ᵥ ψ k) = 0}

def MayerKnillScaling.scalarObstruction {d N : ℕ} (ψ : Fin N → Fin d → ℂ) : Prop :=
  ∀ A, A ∈ MayerKnillScaling.obstructionSpace ψ →
    ∃ z : ℂ, A = z • (1 : Matrix (Fin d) (Fin d) ℂ)

def MayerKnillScaling.hasRate {d N : ℕ} (ψ : Fin N → Fin d → ℂ)
    (scale : ℝ → ℝ) : Prop :=
  ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ ε : ℝ, 0 < ε → ε < δ →
      c * scale ε ≤ MayerKnillScaling.worstInfidelity ψ ε ∧
      MayerKnillScaling.worstInfidelity ψ ε ≤ C * scale ε

/-- The equal-error process-infidelity transition in Mayer and Knill, arXiv:1805.04491v1. -/
def wishpool_target_prop : Prop :=
  ∀ (d N : ℕ) (ψ : Fin N → Fin d → ℂ),
    2 ≤ d → MayerKnillScaling.unitInputs ψ → MayerKnillScaling.spanningInputs ψ →
      MayerKnillScaling.connectedInputs ψ →
      (MayerKnillScaling.scalarObstruction ψ ↔ MayerKnillScaling.hasRate ψ id) ∧
      (¬ MayerKnillScaling.scalarObstruction ψ ↔ MayerKnillScaling.hasRate ψ Real.sqrt)
