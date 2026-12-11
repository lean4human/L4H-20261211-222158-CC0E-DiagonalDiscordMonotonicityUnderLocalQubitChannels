import Mathlib

open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  let Qubit := Matrix (Fin 2) (Fin 2) ℂ
  let Joint := fun n : ℕ => Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ
  let localMap (n : ℕ) (channel : Qubit →ₗ[ℂ] Qubit) (state : Joint n) : Joint n :=
    fun a b => channel (fun i j => state (i, a.2) (j, b.2)) a.1 b.1
  let marginal (n : ℕ) (state : Joint n) : Qubit :=
    fun i j => ∑ b : Fin n, state (i, b) (j, b)
  let pinch (n : ℕ) (basis : Qubit) (state : Joint n) : Joint n :=
    let projector : Fin 2 → Joint n := fun i a b =>
      (basis a.1 i * star (basis b.1 i)) *
        (1 : Matrix (Fin n) (Fin n) ℂ) a.2 b.2
    ∑ i : Fin 2, projector i * state * projector i
  let entropy (n : ℕ) (state : Joint n) (h : Matrix.IsHermitian state) : ℝ :=
    -(∑ i : Fin 2 × Fin n, h.eigenvalues i * Real.log (h.eigenvalues i))
  let isDiagonalDiscord (n : ℕ) (state : Joint n) (value : ℝ) : Prop :=
    ∃ h : Matrix.IsHermitian state,
      IsLeast
        {r : ℝ | ∃ basis : Qubit,
          Matrix.conjTranspose basis * basis = (1 : Qubit) ∧
          (∃ eigenvalues : Fin 2 → ℝ,
            marginal n state = basis *
              Matrix.diagonal (fun i => (eigenvalues i : ℂ)) * Matrix.conjTranspose basis) ∧
          ∃ hp : Matrix.IsHermitian (pinch n basis state),
            r = entropy n (pinch n basis state) hp - entropy n state h}
        value
  ∀ channel : Qubit →ₗ[ℂ] Qubit,
    (∀ x : Qubit, Matrix.trace (channel x) = Matrix.trace x) →
    (∀ (k : ℕ) (x : Joint k), Matrix.PosSemidef x →
      Matrix.PosSemidef (localMap k channel x)) →
    (∀ x y : Qubit,
      Matrix.PosSemidef x → Matrix.trace x = 1 →
      Matrix.PosSemidef y → Matrix.trace y = 1 →
      x * y = y * x → channel x * channel y = channel y * channel x) →
    ∀ (n : ℕ) (state : Joint n),
      0 < n → Matrix.PosSemidef state → Matrix.trace state = 1 →
      (∃ hm : Matrix.IsHermitian (marginal n state), Function.Injective hm.eigenvalues) →
      ∃ inputDiscord outputDiscord : ℝ,
        isDiagonalDiscord n state inputDiscord ∧
        isDiagonalDiscord n (localMap n channel state) outputDiscord ∧
        outputDiscord ≤ inputDiscord
