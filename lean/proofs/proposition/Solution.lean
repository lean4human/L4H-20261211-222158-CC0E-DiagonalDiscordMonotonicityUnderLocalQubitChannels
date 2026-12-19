-- trureturing-ref: df9f8cd72fc7f8076db4f93190bc4a6e8422e945
import Target
import D5.S3.Quantum.Information.DiagonalDiscord.DiagonalDiscordMonotonicity

/-!
Bridge from the frozen target to TrureTuring's theorem
`diagonalDiscord_localChannel_mono_attained` (D5/S3/Quantum/Information/DiagonalDiscord/
DiagonalDiscordMonotonicity.lean, Apache-2.0), which proves monotonicity of diagonal discord
with attained minima for every local CPTP channel preserving classical-quantum states.

The steps below build a TrureTuring channel from the target's linear map, identify the local
channel, pinching, marginal, eigenbasis condition and entropy with the target's matrix
expressions, and derive preservation of classical-quantum states from the commutativity
hypothesis by simultaneous diagonalization of two commuting Hermitian qubit matrices.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix

open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Foundation.FiniteKrausChannel
open D5.S3.Quantum.Divergence.CanonicalChannelDPI
open D5.S3.Quantum.Divergence.VonNeumannEntropyPinching
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Measurement.Auric.CoordinatePinching
open D5.S3.Quantum.Information.DiagonalDiscord.DiagonalDiscordMonotonicity

/-- The target's local action of a qubit map on block `(a.2, b.2)`. -/
noncomputable def CC0E.lmap (n : ℕ)
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  fun a b => Φ (fun i j => X (i, a.2) (j, b.2)) a.1 b.1

/-- The target's partial trace over the second factor. -/
def CC0E.marg (n : ℕ) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ∑ b : Fin n, X (i, b) (j, b)

/-- The target's rank-one projector of column `i`, tensored with the identity. -/
def CC0E.proj (n : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  fun a b => (B a.1 i * star (B b.1 i)) * (1 : Matrix (Fin n) (Fin n) ℂ) a.2 b.2

/-- The target's pinching. -/
def CC0E.pin (n : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  ∑ i : Fin 2, CC0E.proj n B i * X * CC0E.proj n B i

/-- The target's von Neumann entropy. -/
noncomputable def CC0E.ent (n : ℕ) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
    (h : X.IsHermitian) : ℝ :=
  -(∑ i : Fin 2 × Fin n, h.eigenvalues i * Real.log (h.eigenvalues i))

/-- The target's attained diagonal discord. -/
def CC0E.isDD (n : ℕ) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (v : ℝ) : Prop :=
  ∃ h : X.IsHermitian,
    IsLeast
      {r : ℝ | ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
        Matrix.conjTranspose B * B = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
        (∃ e : Fin 2 → ℝ,
          CC0E.marg n X = B * Matrix.diagonal (fun i => (e i : ℂ)) * Matrix.conjTranspose B) ∧
        ∃ hp : (CC0E.pin n B X).IsHermitian,
          r = CC0E.ent n (CC0E.pin n B X) hp - CC0E.ent n X h}
      v

/-- Block `(p, q)` of a joint matrix. -/
def CC0E.blk {n : ℕ} (p q : Fin n) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => X (i, p) (j, q)

/-- The rank-one qubit projector onto column `i`. -/
def CC0E.R (B : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => B a i * star (B b i)

/- The TrureTuring channel of the target map -/

/-- The target's linear map as a TrureTuring quantum channel. Complete positivity is
transported through `flattenCStar`, which has the target's block layout. -/
noncomputable def CC0E.chan (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hTP : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace (Φ x) = Matrix.trace x)
    (hCP : ∀ (k : ℕ) (x : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ),
      x.PosSemidef → (CC0E.lmap k Φ x).PosSemidef) :
    QuantumChannel (Fin 2) (Fin 2) where
  toCompletelyPositiveMap :=
    { toLinearMap := (CStarMatrix.ofMatrixₗ (R := ℂ)).toLinearMap ∘ₗ Φ ∘ₗ
        (CStarMatrix.ofMatrixₗ (R := ℂ)).symm.toLinearMap
      map_cstarMatrix_nonneg' := fun k X hX => by
        have hflat : 0 ≤ CStarMatrix.ofMatrix.symm (flattenCStar k X) :=
          map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm (map_nonneg (flattenCStar k) hX)
        have hpos := hCP k _ (Matrix.nonneg_iff_posSemidef.mp hflat)
        have hout : 0 ≤ CStarMatrix.ofMatrix
            (CC0E.lmap k Φ (CStarMatrix.ofMatrix.symm (flattenCStar k X))) :=
          map_nonneg CStarMatrix.ofMatrixStarAlgEquiv hpos.nonneg
        exact map_nonneg (flattenCStar k).symm hout }
  trace_preserving := fun ρ => hTP (CStarMatrix.ofMatrix.symm ρ)

theorem CC0E.kraus_form (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hTP : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace (Φ x) = Matrix.trace x)
    (hCP : ∀ (k : ℕ) (x : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ),
      x.PosSemidef → (CC0E.lmap k Φ x).PosSemidef)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    Φ Y = ∑ c, (actual_kraus_representation (CC0E.chan Φ hTP hCP)).kraus c * Y *
      ((actual_kraus_representation (CC0E.chan Φ hTP hCP)).kraus c)ᴴ :=
  (actual_kraus_representation (CC0E.chan Φ hTP hCP)).haction Y

theorem CC0E.blk_kron {n : ℕ} (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (p q : Fin n) :
    CC0E.blk p q ((A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * X *
      (B ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) = A * CC0E.blk p q X * B := by
  ext i j
  simp only [CC0E.blk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem CC0E.local_apply (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hTP : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace (Φ x) = Matrix.trace x)
    (hCP : ∀ (k : ℕ) (x : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ),
      x.PosSemidef → (CC0E.lmap k Φ x).PosSemidef)
    (n : ℕ) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    CStarMatrix.ofMatrix.symm ((localChannel (b := Fin n) (CC0E.chan Φ hTP hCP)).toCompletelyPositiveMap
      (CStarMatrix.ofMatrix X)) = CC0E.lmap n Φ X := by
  rw [localChannel_apply]
  ext ⟨r, p⟩ ⟨s, q⟩
  have h := congrFun (congrFun (CC0E.kraus_form Φ hTP hCP (CC0E.blk p q X)) r) s
  change _ = Φ (CC0E.blk p q X) r s
  rw [h, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact congrFun (congrFun (CC0E.blk_kron _ _ X p q) r) s

theorem CC0E.local_state (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hTP : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace (Φ x) = Matrix.trace x)
    (hCP : ∀ (k : ℕ) (x : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ),
      x.PosSemidef → (CC0E.lmap k Φ x).PosSemidef)
    (n : ℕ) (σ : DensityState (Fin 2 × Fin n)) :
    CStarMatrix.ofMatrix.symm ((localChannel (b := Fin n) (CC0E.chan Φ hTP hCP)).mapState σ).1 =
      CC0E.lmap n Φ (CStarMatrix.ofMatrix.symm σ.1) :=
  CC0E.local_apply Φ hTP hCP n (CStarMatrix.ofMatrix.symm σ.1)

/- Pinching -/

theorem CC0E.proj_eq (n : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (j : Fin (Fintype.card (Fin 2))) :
    (localPVM (b := Fin n) U).proj j =
      CC0E.proj n (U : Matrix (Fin 2) (Fin 2) ℂ) ((Fintype.equivFin (Fin 2)).symm j) := by
  change ((U : Matrix (Fin 2) (Fin 2) ℂ) * (coordinatePVM (Fintype.equivFin (Fin 2))).proj j *
    star (U : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) = _
  ext ⟨a, p⟩ ⟨b, q⟩
  simp only [coordinatePVM, CC0E.proj, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Matrix.star_apply, ← Equiv.eq_symm_apply]
  generalize (Fintype.equivFin (Fin 2)).symm j = c
  fin_cases c <;> simp [Matrix.diagonal_apply]

theorem CC0E.pin_eq {n : ℕ} (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (σ : DensityState (Fin 2 × Fin n)) :
    CStarMatrix.ofMatrix.symm (pinch (localPVM U) σ).1 =
      CC0E.pin n U (CStarMatrix.ofMatrix.symm σ.1) := by
  have h := pinchingChannel_apply (localPVM (b := Fin n) U) (CStarMatrix.ofMatrix.symm σ.1)
  change CStarMatrix.ofMatrix.symm ((pinchingChannel (localPVM (b := Fin n) U)).toCompletelyPositiveMap
    (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm σ.1))) = _
  rw [h]
  unfold D5.S3.Observer.Conditioning.unreadState CC0E.pin
  exact Fintype.sum_equiv (Fintype.equivFin (Fin 2)).symm _ _ (fun j => by rw [CC0E.proj_eq])

theorem CC0E.blk_sum {n : ℕ} (p q : Fin n) (f : Fin 2 → Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    CC0E.blk p q (∑ i, f i) = ∑ i, CC0E.blk p q (f i) := by
  ext i j
  simp only [CC0E.blk, Matrix.sum_apply]

theorem CC0E.blk_pin {n : ℕ} (B : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (p q : Fin n) :
    CC0E.blk p q (CC0E.pin n B X) = ∑ i, CC0E.R B i * CC0E.blk p q X * CC0E.R B i := by
  unfold CC0E.pin
  rw [CC0E.blk_sum]
  exact Finset.sum_congr rfl fun i _ => CC0E.blk_kron (CC0E.R B i) (CC0E.R B i) X p q

theorem CC0E.blk_ext {n : ℕ} {X Y : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (h : ∀ p q, CC0E.blk p q X = CC0E.blk p q Y) : X = Y := by
  ext ⟨i, p⟩ ⟨j, q⟩
  exact congrFun (congrFun (h p q) i) j

/-- Qubit pinching in the columns of `U`. -/
theorem CC0E.pin2 (U Z : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i, CC0E.R U i * Z * CC0E.R U i =
      U * Matrix.diagonal (fun i => (star U * Z * U) i i) * star U := by
  ext a b
  simp only [CC0E.R, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
    Matrix.star_apply, Fin.isValue, ite_true, ite_false, mul_zero, add_zero, zero_add,
    one_ne_zero, zero_ne_one]
  ring

theorem CC0E.pin2_sum (U Z : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i, CC0E.R U i * Z * CC0E.R U i = ∑ i, (star U * Z * U) i i • CC0E.R U i := by
  ext a b
  simp only [CC0E.R, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.star_apply, smul_eq_mul]
  ring

theorem CC0E.pin2_fix {W Z : Matrix (Fin 2) (Fin 2) ℂ} (h2 : W * star W = 1)
    (hD : (star W * Z * W).IsDiag) : ∑ i, CC0E.R W i * Z * CC0E.R W i = Z := by
  have hdd : (Matrix.diagonal fun i => (star W * Z * W) i i) = star W * Z * W := hD.diagonal_diag
  rw [CC0E.pin2, hdd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul,
    Matrix.mul_assoc, h2, Matrix.mul_one]

/- Marginal eigenbases and entropy -/

theorem CC0E.diag_iff {M U : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (star U * M * U).IsDiag ↔
      ∃ e : Fin 2 → ℝ, M = U * Matrix.diagonal (fun i => (e i : ℂ)) * Matrix.conjTranspose U := by
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  constructor
  · intro hD
    have hDh : (star U * M * U).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM.eq, ← Matrix.star_eq_conjTranspose,
        ← Matrix.star_eq_conjTranspose, star_star, Matrix.mul_assoc]
    refine ⟨fun i => ((star U * M * U) i i).re, ?_⟩
    have hre : (fun i => ((((star U * M * U) i i).re : ℝ) : ℂ)) = Matrix.diag (star U * M * U) :=
      funext fun i => Complex.conj_eq_iff_re.mp (hDh.apply i i)
    rw [hre, hD.diagonal_diag, ← Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
  · rintro ⟨e, rfl⟩
    rw [← Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul,
      Matrix.mul_assoc, h1, Matrix.mul_one]
    exact Matrix.isDiag_diagonal _

theorem CC0E.elig_iff {n : ℕ} (σ : DensityState (Fin 2 × Fin n))
    (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Eligible σ U ↔ ∃ e : Fin 2 → ℝ, CC0E.marg n (CStarMatrix.ofMatrix.symm σ.1) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun i => (e i : ℂ)) *
        Matrix.conjTranspose (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hM : (CC0E.marg n (CStarMatrix.ofMatrix.symm σ.1)).IsHermitian :=
    (density_posSemidef (marginalRight σ)).isHermitian
  change (star (U : Matrix (Fin 2) (Fin 2) ℂ) * CC0E.marg n (CStarMatrix.ofMatrix.symm σ.1) *
    (U : Matrix (Fin 2) (Fin 2) ℂ)).IsDiag ↔ _
  exact CC0E.diag_iff hM U.2

theorem CC0E.ent_vn {n : ℕ} (σ : DensityState (Fin 2 × Fin n))
    (h : (CStarMatrix.ofMatrix.symm σ.1).IsHermitian) :
    CC0E.ent n (CStarMatrix.ofMatrix.symm σ.1) h = vonNeumannEntropy σ := by
  have e := entropy_eq_spectral σ
  unfold spectralEntropy at e
  refine Eq.trans ?_ e.symm
  unfold CC0E.ent
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.negMulLog, neg_mul]

/- Classical-quantum states are preserved -/

theorem CC0E.R_psd (U : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) : (CC0E.R U i).PosSemidef := by
  have h : CC0E.R U i = (Matrix.of fun (a : Fin 2) (_ : Fin 1) => U a i) *
      (Matrix.of fun (a : Fin 2) (_ : Fin 1) => U a i)ᴴ := by
    ext a b
    simp [CC0E.R, Matrix.mul_apply]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem CC0E.R_tr {U : Matrix (Fin 2) (Fin 2) ℂ} (h1 : star U * U = 1) (i : Fin 2) :
    (CC0E.R U i).trace = 1 := by
  have h := congrFun (congrFun h1 i) i
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq] at h
  simp only [Matrix.trace, Matrix.diag, CC0E.R, Fin.sum_univ_two]
  linear_combination h

theorem CC0E.R_comm {U : Matrix (Fin 2) (Fin 2) ℂ} (h1 : star U * U = 1) :
    CC0E.R U 0 * CC0E.R U 1 = CC0E.R U 1 * CC0E.R U 0 := by
  have h01 := congrFun (congrFun h1 0) 1
  have h10 := congrFun (congrFun h1 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_ne,
    ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Fin.isValue] at h01 h10
  ext a b
  simp only [CC0E.R, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (U a 0 * star (U b 1)) * h01 - (U a 1 * star (U b 0)) * h10

theorem CC0E.phi_psd (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hTP : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace (Φ x) = Matrix.trace x)
    (hCP : ∀ (k : ℕ) (x : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ),
      x.PosSemidef → (CC0E.lmap k Φ x).PosSemidef)
    {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.PosSemidef) : (Φ Y).PosSemidef := by
  rw [CC0E.kraus_form Φ hTP hCP Y]
  exact Matrix.posSemidef_sum _ fun c _ => hY.mul_mul_conjTranspose_same _

/-- Two commuting Hermitian qubit matrices are diagonal in one unitary basis. -/
theorem CC0E.sd2 {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A * B = B * A) :
    ∃ W : Matrix.unitaryGroup (Fin 2) ℂ,
      (star (W : Matrix (Fin 2) (Fin 2) ℂ) * A * W).IsDiag ∧
        (star (W : Matrix (Fin 2) (Fin 2) ℂ) * B * W).IsDiag := by
  have hdA : star (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) * A *
      (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  have hdB : star (hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) * B *
      (hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
    have h := hB.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  by_cases hl : hA.eigenvalues 0 = hA.eigenvalues 1
  · refine ⟨hB.eigenvectorUnitary, ?_, ?_⟩
    · have hD : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
          ((hA.eigenvalues 0 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hl]
      have hAc : A = ((hA.eigenvalues 0 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have hs := hA.spectral_theorem
        rw [hD, map_smul, map_one] at hs
        exact hs
      rw [hAc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Unitary.coe_star_mul_self]
      exact Matrix.isDiag_smul_one _ _
    · rw [hdB]
      exact Matrix.isDiag_diagonal _
  · refine ⟨hA.eigenvectorUnitary, ?_, ?_⟩
    · rw [hdA]
      exact Matrix.isDiag_diagonal _
    · have hVV : (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
          star (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
        Unitary.coe_mul_star_self _
      have hc : (star (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) * A *
            (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)) *
          (star (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) * B *
            (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)) =
          (star (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) * B *
            (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)) *
          (star (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) * A *
            (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
            (star (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)), hVV, Matrix.one_mul,
          ← Matrix.mul_assoc (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
            (star (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)), hVV, Matrix.one_mul,
          ← Matrix.mul_assoc A B, hAB, Matrix.mul_assoc]
      rw [hdA] at hc
      intro i j hij
      have hij' := congrFun (congrFun hc i) j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij'
      have hne : ((hA.eigenvalues i : ℝ) : ℂ) ≠ ((hA.eigenvalues j : ℝ) : ℂ) := by
        intro he
        apply hl
        have he' : hA.eigenvalues i = hA.eigenvalues j := Complex.ofReal_injective he
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact he'
        · exact he'.symm
        · exact absurd rfl hij
      have hz : (((hA.eigenvalues i : ℝ) : ℂ) - ((hA.eigenvalues j : ℝ) : ℂ)) *
          (star (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) * B *
            (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)) i j = 0 := by
        simp only [Function.comp_apply] at hij'
        linear_combination hij'
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

theorem CC0E.cq (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hTP : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace (Φ x) = Matrix.trace x)
    (hCP : ∀ (k : ℕ) (x : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ),
      x.PosSemidef → (CC0E.lmap k Φ x).PosSemidef)
    (hComm : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ,
      x.PosSemidef → Matrix.trace x = 1 → y.PosSemidef → Matrix.trace y = 1 →
        x * y = y * x → Φ x * Φ y = Φ y * Φ x)
    (n : ℕ) : PreservesCQ (localChannel (b := Fin n) (CC0E.chan Φ hTP hCP)) := by
  rintro σ ⟨U, hU⟩
  have hX : CC0E.pin n U (CStarMatrix.ofMatrix.symm σ.1) = CStarMatrix.ofMatrix.symm σ.1 := by
    rw [← CC0E.pin_eq U σ, hU]
  have h1 : star (U : Matrix (Fin 2) (Fin 2) ℂ) * U = 1 := Unitary.coe_star_mul_self U
  have hblk : ∀ p q, CC0E.blk p q (CStarMatrix.ofMatrix.symm σ.1) =
      ∑ i, (star (U : Matrix (Fin 2) (Fin 2) ℂ) * CC0E.blk p q (CStarMatrix.ofMatrix.symm σ.1) *
        (U : Matrix (Fin 2) (Fin 2) ℂ)) i i • CC0E.R U i := by
    intro p q
    conv_lhs => rw [← hX]
    rw [CC0E.blk_pin, CC0E.pin2_sum]
  obtain ⟨W, hW0, hW1⟩ := CC0E.sd2 (CC0E.phi_psd Φ hTP hCP (CC0E.R_psd U 0)).isHermitian
    (CC0E.phi_psd Φ hTP hCP (CC0E.R_psd U 1)).isHermitian
    (hComm _ _ (CC0E.R_psd U 0) (CC0E.R_tr h1 0) (CC0E.R_psd U 1) (CC0E.R_tr h1 1)
      (CC0E.R_comm h1))
  refine ⟨W, ?_⟩
  apply Subtype.ext
  change CStarMatrix.ofMatrix.symm (pinch (localPVM W)
      ((localChannel (b := Fin n) (CC0E.chan Φ hTP hCP)).mapState σ)).1 =
    CStarMatrix.ofMatrix.symm ((localChannel (b := Fin n) (CC0E.chan Φ hTP hCP)).mapState σ).1
  rw [CC0E.pin_eq, CC0E.local_state]
  apply CC0E.blk_ext
  intro p q
  rw [CC0E.blk_pin]
  apply CC0E.pin2_fix (Unitary.coe_mul_star_self W)
  change (star (W : Matrix (Fin 2) (Fin 2) ℂ) * Φ (CC0E.blk p q (CStarMatrix.ofMatrix.symm σ.1)) *
    (W : Matrix (Fin 2) (Fin 2) ℂ)).IsDiag
  rw [hblk p q, map_sum, Fin.sum_univ_two, map_smul, map_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact (hW0.smul _).add (hW1.smul _)

/- Attained discord values -/

theorem CC0E.isDD_of {n : ℕ} (σ : DensityState (Fin 2 × Fin n))
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (hU : Eligible σ U)
    (hmin : IsMinOn (basisGain σ) {W | Eligible σ W} U) :
    CC0E.isDD n (CStarMatrix.ofMatrix.symm σ.1) (basisGain σ U) := by
  have hpin : ∀ W : Matrix.unitaryGroup (Fin 2) ℂ,
      (CC0E.pin n W (CStarMatrix.ofMatrix.symm σ.1)).IsHermitian := fun W => by
    rw [← CC0E.pin_eq]
    exact (density_posSemidef _).isHermitian
  have hgain : ∀ (W : Matrix.unitaryGroup (Fin 2) ℂ)
      (hp : (CC0E.pin n W (CStarMatrix.ofMatrix.symm σ.1)).IsHermitian)
      (h : (CStarMatrix.ofMatrix.symm σ.1).IsHermitian),
      basisGain σ W = CC0E.ent n (CC0E.pin n W (CStarMatrix.ofMatrix.symm σ.1)) hp -
        CC0E.ent n (CStarMatrix.ofMatrix.symm σ.1) h := by
    intro W hp h
    have hc : ∀ {X Y : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ} (e : X = Y)
        (hX : X.IsHermitian) (hY : Y.IsHermitian), CC0E.ent n X hX = CC0E.ent n Y hY := by
      intro X Y e hX hY
      subst e
      rfl
    unfold basisGain
    rw [CC0E.ent_vn σ h, hc (CC0E.pin_eq W σ).symm hp
      (density_posSemidef (pinch (localPVM W) σ)).isHermitian, CC0E.ent_vn]
  refine ⟨(density_posSemidef σ).isHermitian,
    ⟨U, Unitary.coe_star_mul_self U, (CC0E.elig_iff σ U).mp hU, hpin U, hgain U _ _⟩, ?_⟩
  rintro r ⟨B, hB, he, hp, rfl⟩
  let W : Matrix.unitaryGroup (Fin 2) ℂ := ⟨B, Matrix.mem_unitaryGroup_iff'.mpr hB⟩
  have hW : Eligible σ W := (CC0E.elig_iff σ W).mpr he
  rw [← hgain W hp]
  exact hmin hW

theorem CC0E.main :
    ∀ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
    (∀ x : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace (Φ x) = Matrix.trace x) →
    (∀ (k : ℕ) (x : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ),
      x.PosSemidef → (CC0E.lmap k Φ x).PosSemidef) →
    (∀ x y : Matrix (Fin 2) (Fin 2) ℂ,
      x.PosSemidef → Matrix.trace x = 1 → y.PosSemidef → Matrix.trace y = 1 →
        x * y = y * x → Φ x * Φ y = Φ y * Φ x) →
    ∀ (n : ℕ) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ),
      0 < n → X.PosSemidef → Matrix.trace X = 1 →
      (∃ hm : (CC0E.marg n X).IsHermitian, Function.Injective hm.eigenvalues) →
      ∃ inputDiscord outputDiscord : ℝ,
        CC0E.isDD n X inputDiscord ∧ CC0E.isDD n (CC0E.lmap n Φ X) outputDiscord ∧
          outputDiscord ≤ inputDiscord := by
  intro Φ hTP hCP hComm n X hn hX htr _
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ρ : DensityState (Fin 2 × Fin n) :=
    ⟨CStarMatrix.ofMatrix X, map_nonneg CStarMatrix.ofMatrixStarAlgEquiv hX.nonneg, htr⟩
  obtain ⟨U, V, hU, hV, hUmin, hVmin, hle⟩ :=
    diagonalDiscord_localChannel_mono_attained (CC0E.chan Φ hTP hCP) (CC0E.cq Φ hTP hCP hComm n) ρ
  refine ⟨basisGain ρ U,
    basisGain ((localChannel (b := Fin n) (CC0E.chan Φ hTP hCP)).mapState ρ) V,
    CC0E.isDD_of ρ U hU hUmin, ?_, hle⟩
  have h := CC0E.isDD_of _ V hV hVmin
  rw [CC0E.local_state] at h
  exact h

theorem wishpool_solution : wishpool_target_prop := CC0E.main
