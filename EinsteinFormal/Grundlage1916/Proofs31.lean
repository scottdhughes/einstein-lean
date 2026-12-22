import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Grundlage1916.Proofs30
import EinsteinFormal.Grundlage1916.Statements31

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 15, leg 31

The seventeen Props of `Statements31.lean`.

* The jet (pp. 804–805): along a line (G + εH, D + εE) every `ΓJ` has a derivative at 0 (`hasDerivAt_ΓJ_line`); the
  first δH row is the product rule on `LagJ`, the factor 2 from the symmetry of G and the relabelling
  (σ, τ, α, β) ↦ (τ, σ, β, α) (`sum4_swap`), the second the product rule on g^{μν} Γ^β_{να} (`eqDeltaH804`). The
  bracket of p. 804 with
  ∂g_{αλ}/∂x_ν is g^{μν} Γ^β_{να} at every jet with D symmetric (`dlow` symmetric in its last two indices, leg 3's
  `dlow_symm`); as printed it fails at the jet g^{μν} = (4) (`etaM`) on the line D = εE₁, E₁ the array with the single
  entry g^{11}_1 = 1 (`E1`): the two sides are ε/2 and −ε/2 (`lhs804_eta_E1`, `rhs804p_eta_E1`, `eqDeltaGGam`).
* The cancellation: `XJ` is antisymmetric in μ, β (`XJ_anti`), so its sum against the symmetric Γ^α_{μβ} is 0 at
  every ε (`sum_symm_antisymm`); by (31) in the form of `dlow` the first term is ½ g^{μβ}_α (`first_term31`,
  `eqCancel805`); δH = −Γ Γ δg^{μν} + Γ^α_{μβ} δg^{μβ}_α is leg 3's (19), (19a) (`eqDeltaH805`; the printed minus
  fails at the
  jet of the first bullet along E^α_{μβ} = Γ^α_{μβ}, where it would make Σ (Γ^α_{μβ})² = 0 while Γ¹₁₁ = −½,
  `ΓJ_eta_E1_000`); (48) is the same, unique by the variation along the difference of two symmetric coefficient sets, a
  sum of squares (leg 3's `sq_sum_zero2`, `sq_sum_zero3`; `eq48`).
* Along a field: for g symmetric on an open set, `gup` is (g⁻¹)ᵀ = g⁻¹ (`gup_inv`, `gup_inv_mat`), so `gdu`, `Gam45`,
  `H47a` and `row47` are leg 3's `gd`, `Γ`, `Lag` and `L16a` there (`gdu_eq_gd`, `gam45_ev`, `H47a_eq_Lag`,
  `row47_eq_L16a`); (47b) through leg 3's `eq18_16a` and leg 30's `eq47` (`eq47b`); "die Gleichung" through the
  derivatives `pd_H47a`, `pd_gdu`, `pd_SΓ` and leg 3's p. 784 identity `eq784a_id` (`eq805`); (49) as (20a) of 4
  November (`eq49`).
* (50) and the mixed form: κt^α_σ = ½δ^α_σ H − g^{μν} Γ^α_{μβ} Γ^β_{νσ} by (34) in Γ form, with no use of √−g = 1
  (`kt49_eq_rhs50`, through leg 3's `trace_field` and the renaming `swap50`); the print's α in the first term forces
  H = 0 (`sum_h50`, `eq50_alg`); the three mixed rows and the substitution by (50) (`alg806`, `eqMixed806`); (51) ⟺
  (47) at each point, g^{νσ} being invertible, and with √−g = 1 on an open set through `eq47` (`eq51`).
* The squeeze `sqz` (Einstein's x ↦ (e^{x₄}x₁, e^{−x₄}x₂, x₃, x₄)): its Jacobian (`jacS`, `jac_sqz`) has determinant 1
  (`jacS_det`); for every substitution φ with invertible Jacobian, Γ^τ_{μν} of `flatPull φ` is minus
  Σ_κ (∂φ/∂x)⁻¹_{τκ} ∂²φ_κ/∂x_μ∂x_ν (`chr23_flatPull`, through `gup_g3` and `br_flatPull`); for `sqz` the nonzero
  ones are Γ¹₁₄ = Γ¹₄₁ = −1, Γ¹₄₄ = −x₁, Γ²₂₄ = Γ²₄₂ = 1, Γ²₄₄ = −x₂ (`gamS`, `gam_sqz`); √−g = 1 (`sqrtg_sqz`),
  H = 2 (`H_sqz`), the sums of `h50` are (1, 1, 0, 0) (`h50_sqz`), t⁴₄ = 1/κ (`t49_sqz33`), and the first row of (47) is
  0 through leg 28's `eq44Tensor` and leg 30's `eq47` (`sqz_law`, `B44_sqz`, `row47_sqz`); in K₀ t = 0 (`t49_flat`)
  (`eq50`, `eqNoTensor`).
* The constrained reading: Jacobi's formula through leg 27's `hasFDerivAt_det` with adj(G⁻¹) = det(G⁻¹) G; the
  annihilator of {h symmetric : Σ g_{μν} h^{μν} = 0} by the pair tests h = c(e_{μν} + e_{νμ}) − d(e_{ab} + e_{ba})
  (`pairTest`, `sum_pairTest`); the field is leg 30's `uG`, with √−g = 1 and B_{μν} = 3 g_{μν}, so the first row of
  (47) is 3 g_{μν} (`eqConstrained`).
* (49) where √−g = 1 in any system: B_{μν} = 0 carried by leg 28's `eq44Tensor`, the first row of (47) = B_{μν} on the
  open set e(U) by `eq47`, then `eq49` (`eq49Unimodular`).
* (49a): ∫_V t⁴ dV is differentiated under the integral (Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
  with `hasDerivAt_snoc`), (49) on the slice turns ∂t⁴/∂x₄ into −Σ ∂tⁱ/∂xᵢ, and Mathlib's divergence theorem on a box
  (`integral_divergence_of_hasFDerivAt_off_countable'`, through `snocL`, `hasFDerivAt_snoc`, `snoc_single`) gives the
  faces (`eq49a`); for a field, t^α_σ is C¹ where g is C² (`t49_C1`, `eq49aField`).
* Further lemmas: of the hypotheses of the two rows of p. 804 only G symmetric and det G ≠ 0 are used
  (`eqDeltaH804_general`, which carries the proof of `eqDeltaH804`), and the symmetry of G is needed: the g^{μν} with
  g^{12} = 1, g^{21} = 0 (`Gtri`, det 1), D = `E1`, E with δg^{12}_1 = δg^{21}_1 = 1 (`Etri`), H = 0, along which H is
  −¼ + ε/2 while the first row's right side is 0 (`ΓJ_line_D`, `lagJ_tri_line`, `deltaH804_needs_symm_G`); the
  coefficients of (48) give the first variation only along symmetric directions (E antisymmetric in its last two indices
  at g^{μν} = δ_{μν}: H = −¼ + 2ε − 2ε², the derivative 2, the coefficients' value 0, `eq48_needs_symm_directions`); the
  uniqueness of (48) and the annihilator clause of `EqConstrained` need symmetric coefficients, an antisymmetric part
  pairing to 0 with every symmetric variation (`eq48_needs_symm_coefficients`, `eqConstrained_needs_symm_E`); and the
  hypotheses of `Eq49Unimodular` are met by e = `sqz`, whose Jacobian varies, with g = `flatPull sqz` and g′ = (4)
  (`cov2_g3`, `eq49Unimodular_nonvacuous`).
-/

open Einstein1915.Nov4 (Pt pd pd2 br dlow brJ ΓJ LagJ Lag gd t20a rhs20b pd_add pd_sub pd_mul pd_sum pd_const
  pd_eq_of_eventuallyEq pd_neg pd_const_mul differentiableAt_pd pd2_comm dlow_symm ΓJ_symm)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1916.Grundlage

/-! ## The jet: lines, and the rows of pp. 804–805 -/

section Jet

variable (G H : Matrix (Fin 4) (Fin 4) ℝ) (D E : Fin 4 → Fin 4 → Fin 4 → ℝ)

/-- The line of jets through (G, D) with direction (H, E). -/
abbrev lG (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := G + ε • H
abbrev lD (ε : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c a b => D c a b + ε * E c a b

theorem hasDerivAt_lG (a b : Fin 4) : HasDerivAt (fun t : ℝ => (G + t • H) a b) (H a b) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (H a b)).const_add (G a b)

theorem hasDerivAt_lD (c a b : Fin 4) : HasDerivAt (fun t : ℝ => D c a b + t * E c a b) (E c a b) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (E c a b)).const_add (D c a b)

variable {G} in
theorem hasDerivAt_ΓJ_line (hdet : G.det ≠ 0) (μ ν σ : Fin 4) :
    HasDerivAt (fun t : ℝ => ΓJ (G + t • H) (fun c a b => D c a b + t * E c a b) μ ν σ)
      (deriv (fun t : ℝ => ΓJ (G + t • H) (fun c a b => D c a b + t * E c a b) μ ν σ) 0) 0 := by
  have hGd : ∀ a b, DifferentiableAt ℝ (fun t : ℝ => (G + t • H) a b) 0 :=
    fun a b => (hasDerivAt_lG G H a b).differentiableAt
  have hDd : ∀ c a b, DifferentiableAt ℝ (fun t : ℝ => D c a b + t * E c a b) 0 :=
    fun c a b => (hasDerivAt_lD D E c a b).differentiableAt
  exact (Einstein1915.Nov4.differentiableAt_ΓJ hGd
    (Einstein1915.Nov4.differentiableAt_inv' hGd (by simpa using hdet)) hDd μ ν σ).hasDerivAt

end Jet

/-- Relabelling (σ, τ, α, β) ↦ (τ, σ, β, α) in a fourfold sum. -/
theorem sum4_swap (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ σ, ∑ τ, ∑ α, ∑ β, f σ τ α β = ∑ σ, ∑ τ, ∑ α, ∑ β, f τ σ β α := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- For `EqDeltaH804`: of its hypotheses only G symmetric and det G ≠ 0 are used. Both rows of p. 804 hold along every
line of jets through (G, D) with D, H and E arbitrary (the statement takes all four symmetric). The symmetry of G is
needed (`deltaH804_needs_symm_G`). -/
theorem eqDeltaH804_general (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hdet : G.det ≠ 0)
    (hG : ∀ μ ν, G μ ν = G ν μ) (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    HasDerivAt (fun ε : ℝ => LagJ (G + ε • H) (fun c a b => D c a b + ε * E c a b))
        (∑ μ, ∑ ν, ∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β * H μ ν
          + 2 * ∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν * ΓJ G D μ β α
              * deriv (fun ε : ℝ => ΓJ (G + ε • H) (fun c a b => D c a b + ε * E c a b) ν α β) 0) 0
      ∧ ∑ μ, ∑ ν, ∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β * H μ ν
          + 2 * ∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν * ΓJ G D μ β α
              * deriv (fun ε : ℝ => ΓJ (G + ε • H) (fun c a b => D c a b + ε * E c a b) ν α β) 0
        = -∑ μ, ∑ ν, ∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β * H μ ν
          + 2 * ∑ α, ∑ μ, ∑ β, ΓJ G D μ β α
              * deriv (fun ε : ℝ => ∑ ν, (G + ε • H) μ ν
                  * ΓJ (G + ε • H) (fun c a b => D c a b + ε * E c a b) ν α β) 0 := by
  set γ : Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun μ ν σ => deriv (fun t : ℝ => ΓJ (G + t • H) (fun c a b => D c a b + t * E c a b) μ ν σ) 0 with hγdef
  have hγ := hasDerivAt_ΓJ_line H D E hdet
  have hl0 : G + (0 : ℝ) • H = G := by simp
  have hd0 : (fun c a b => D c a b + (0 : ℝ) * E c a b) = D := by funext c a b; simp
  have hLag : HasDerivAt (fun t : ℝ => LagJ (G + t • H) (fun c a b => D c a b + t * E c a b))
      (∑ σ, ∑ τ, ∑ α, ∑ β, ((H σ τ * ΓJ G D σ β α + G σ τ * γ σ β α) * ΓJ G D τ α β
        + G σ τ * ΓJ G D σ β α * γ τ α β)) 0 := by
    have := HasDerivAt.fun_sum fun σ (_ : σ ∈ Finset.univ) => HasDerivAt.fun_sum fun τ (_ : τ ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun α (_ : α ∈ Finset.univ) => HasDerivAt.fun_sum fun β (_ : β ∈ Finset.univ) =>
        ((hasDerivAt_lG G H σ τ).fun_mul (hγ σ β α)).fun_mul (hγ τ α β)
    beta_reduce at this
    rw [hl0, hd0] at this
    exact this
  have hswap : ∑ σ, ∑ τ, ∑ α, ∑ β, G σ τ * γ σ β α * ΓJ G D τ α β
      = ∑ σ, ∑ τ, ∑ α, ∑ β, G σ τ * ΓJ G D σ β α * γ τ α β := by
    rw [sum4_swap]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => by rw [hG τ σ]; ring
  have hval : ∑ σ, ∑ τ, ∑ α, ∑ β, ((H σ τ * ΓJ G D σ β α + G σ τ * γ σ β α) * ΓJ G D τ α β
        + G σ τ * ΓJ G D σ β α * γ τ α β)
      = ∑ μ, ∑ ν, ∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β * H μ ν
        + 2 * ∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν * ΓJ G D μ β α * γ ν α β := by
    have e : ∀ σ τ α β, (H σ τ * ΓJ G D σ β α + G σ τ * γ σ β α) * ΓJ G D τ α β
        + G σ τ * ΓJ G D σ β α * γ τ α β
        = ΓJ G D σ β α * ΓJ G D τ α β * H σ τ + G σ τ * γ σ β α * ΓJ G D τ α β
          + G σ τ * ΓJ G D σ β α * γ τ α β := fun _ _ _ _ => by ring
    simp only [e, Finset.sum_add_distrib, hswap]
    ring
  refine ⟨hLag.congr_deriv (by rw [hval]), ?_⟩
  have hP : ∀ μ α β, deriv (fun t : ℝ => ∑ ν, (G + t • H) μ ν
      * ΓJ (G + t • H) (fun c a b => D c a b + t * E c a b) ν α β) 0
        = ∑ ν, (H μ ν * ΓJ G D ν α β + G μ ν * γ ν α β) := by
    intro μ α β
    have := HasDerivAt.fun_sum fun ν (_ : ν ∈ Finset.univ) => (hasDerivAt_lG G H μ ν).fun_mul (hγ ν α β)
    beta_reduce at this
    rw [hl0, hd0] at this
    exact this.deriv
  simp only [hP]
  have e2 : ∑ α, ∑ μ, ∑ β, ΓJ G D μ β α * ∑ ν, (H μ ν * ΓJ G D ν α β + G μ ν * γ ν α β)
      = ∑ μ, ∑ ν, ∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β * H μ ν
        + ∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν * ΓJ G D μ β α * γ ν α β := by
    simp only [Fin.sum_univ_four]
    ring
  rw [e2]
  ring

theorem eqDeltaH804 : EqDeltaH804 := fun G D hdet hG _ H E _ _ => eqDeltaH804_general G D hdet hG H E

/-! ## The witness jet: g^{μν} = (4), g^{μν}_σ with one entry -/

/-- The constant values (4) as a matrix. -/
noncomputable def etaM : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, -1, -1, 1]

/-- The array with D₀₀₀ = 1 and every other entry 0. -/
def E1 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c a b => if c = 0 ∧ a = 0 ∧ b = 0 then 1 else 0

theorem etaM_mul : etaM * etaM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [etaM, Matrix.mul_apply, Fin.sum_univ_four]

theorem etaM_inv : etaM⁻¹ = etaM := Matrix.inv_eq_left_inv etaM_mul

theorem etaM_det : etaM.det = -1 := by simp [etaM, Matrix.det_diagonal, Fin.prod_univ_four]

theorem etaM_symm (a b : Fin 4) : etaM a b = etaM b a := by
  fin_cases a <;> fin_cases b <;> simp [etaM]

theorem E1_symm (c a b : Fin 4) : E1 c a b = E1 c b a := by
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [E1]

theorem ΓJ_scale (G : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ) (ε : ℝ) (μ ν σ : Fin 4) :
    ΓJ G (fun c a b => (0 : Fin 4 → Fin 4 → Fin 4 → ℝ) c a b + ε * E c a b) μ ν σ = ε * ΓJ G E μ ν σ := by
  simp only [ΓJ, brJ, dlow, Pi.zero_apply, zero_add, Fin.sum_univ_four]
  ring

theorem rhs804p_scale (G : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ) (ε : ℝ) (μ α β : Fin 4) :
    rhs804p G (fun c a b => (0 : Fin 4 → Fin 4 → Fin 4 → ℝ) c a b + ε * E c a b) μ α β = ε * rhs804p G E μ α β := by
  simp only [rhs804p, dlow, Pi.zero_apply, zero_add, Fin.sum_univ_four]
  ring

theorem ΓJ_eta_E1_000 : ΓJ etaM E1 0 0 0 = -(1 / 2) := by
  simp only [ΓJ, brJ, dlow, etaM_inv]
  norm_num [etaM, E1, Fin.sum_univ_four]

theorem lhs804_eta_E1 : ∑ ν, etaM 0 ν * ΓJ etaM E1 ν 0 0 = 1 / 2 := by
  simp only [ΓJ, brJ, dlow, etaM_inv]
  norm_num [etaM, E1, Fin.sum_univ_four]

theorem rhs804p_eta_E1 : rhs804p etaM E1 0 0 0 = -(1 / 2) := by
  simp only [rhs804p, dlow, etaM_inv]
  norm_num [etaM, E1, Fin.sum_univ_four]

theorem eqDeltaGGam : EqDeltaGGam := by
  refine ⟨fun G D hD μ α β => ?_, ?_⟩
  · have h3 : ∀ ν l, dlow G D l ν α = dlow G D l α ν := fun ν l => dlow_symm G D hD l ν α
    simp only [ΓJ, brJ, rhs804, h3, Finset.mul_sum, mul_neg, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun l _ => by ring
  · refine ⟨etaM, 0, 0, E1, by rw [etaM_det]; norm_num, etaM_symm, fun _ _ _ => rfl, fun _ _ => rfl, E1_symm,
      0, 0, 0, ?_⟩
    have hL : (fun ε : ℝ => ∑ ν, (etaM + ε • (0 : Matrix (Fin 4) (Fin 4) ℝ)) 0 ν
        * ΓJ (etaM + ε • (0 : Matrix (Fin 4) (Fin 4) ℝ))
            (fun c a b => (0 : Fin 4 → Fin 4 → Fin 4 → ℝ) c a b + ε * E1 c a b) ν 0 0)
        = fun ε => ε * (1 / 2) := by
      funext ε
      simp only [smul_zero, add_zero, ΓJ_scale, ← lhs804_eta_E1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    have hR : (fun ε : ℝ => rhs804p (etaM + ε • (0 : Matrix (Fin 4) (Fin 4) ℝ))
        (fun c a b => (0 : Fin 4 → Fin 4 → Fin 4 → ℝ) c a b + ε * E1 c a b) 0 0 0) = fun ε => ε * -(1 / 2) := by
      funext ε
      simp only [smul_zero, add_zero, rhs804p_scale, rhs804p_eta_E1]
    rw [hL, hR]
    simp only [deriv_mul_const_field', deriv_id'']
    norm_num

/-- A sum Σ S^α_{μβ} X_α^{μβ} with S symmetric and X antisymmetric in μ, β is 0. -/
theorem sum_symm_antisymm (S X : Fin 4 → Fin 4 → Fin 4 → ℝ) (hS : ∀ μ β α, S μ β α = S β μ α)
    (hX : ∀ α μ β, X α μ β = -X α β μ) : ∑ α, ∑ μ, ∑ β, S μ β α * X α μ β = 0 := by
  have key : ∀ α, ∑ μ, ∑ β, S μ β α * X α μ β = -∑ μ, ∑ β, S μ β α * X α μ β := by
    intro α
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hS β μ α, hX α β μ]; ring
  have h : ∑ α, ∑ μ, ∑ β, S μ β α * X α μ β = -∑ α, ∑ μ, ∑ β, S μ β α * X α μ β := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ => key α
  linarith

theorem XJ_anti (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (α μ β : Fin 4) :
    XJ G D α μ β = -XJ G D α β μ := by
  rw [XJ, XJ, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

theorem first_term31 (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hdet : G.det ≠ 0)
    (hG : ∀ a b, G a b = G b a) (α μ β : Fin 4) :
    ∑ ν, ∑ l, G μ ν * G β l * dlow G D α ν l = -D α μ β := by
  have h := Einstein1915.Nov4.sandwich G hdet hG (D α) β μ
  rw [← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [dlow]
  ring

theorem eqCancel805 : EqCancel805 := by
  refine ⟨XJ_anti, fun G D hD H E => ?_, first_term31, fun G D hdet hG H E hH α μ β => ?_⟩
  · have h0 : (fun ε : ℝ => ∑ α, ∑ μ, ∑ β,
        ΓJ G D μ β α * XJ (G + ε • H) (fun c a b => D c a b + ε * E c a b) α μ β) = fun _ => 0 := by
      funext ε
      exact sum_symm_antisymm (ΓJ G D) _ (fun μ β α => ΓJ_symm G D hD μ β α) (XJ_anti _ _)
    rw [h0]
    exact hasDerivAt_const 0 0
  · have hGd : ∀ a b, DifferentiableAt ℝ (fun t : ℝ => (G + t • H) a b) 0 :=
      fun a b => (hasDerivAt_lG G H a b).differentiableAt
    have hdet_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (G + t • H).det ≠ 0 :=
      (Einstein1915.Nov4.differentiableAt_det' hGd).continuousAt.eventually_ne (by simpa using hdet)
    have hev : (fun ε : ℝ => -(1 / 2) * ∑ ν, ∑ l, (G + ε • H) μ ν * (G + ε • H) β l
          * dlow (G + ε • H) (fun c a b => D c a b + ε * E c a b) α ν l)
        =ᶠ[𝓝 0] fun ε => 1 / 2 * (D α μ β + ε * E α μ β) := by
      filter_upwards [hdet_ev] with ε hε
      rw [first_term31 _ _ hε (fun a b => by simp [hG a b, hH a b])]
      ring
    have hd : HasDerivAt (fun ε : ℝ => 1 / 2 * (D α μ β + ε * E α μ β)) (1 / 2 * E α μ β) 0 :=
      (hasDerivAt_lD D E α μ β).const_mul _
    exact hd.congr_of_eventuallyEq hev

theorem eqDeltaH805 : EqDeltaH805 := by
  have hpos : ∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ), G.det ≠ 0 →
      (∀ μ ν, G μ ν = G ν μ) → (∀ σ μ ν, D σ μ ν = D σ ν μ) →
      ∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ μ ν, H μ ν = H ν μ) → (∀ σ μ ν, E σ μ ν = E σ ν μ) →
        HasDerivAt (fun ε : ℝ => LagJ (G + ε • H) (fun c a b => D c a b + ε * E c a b))
          (-∑ μ, ∑ ν, ∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β * H μ ν
            + ∑ α, ∑ μ, ∑ β, ΓJ G D μ β α * E α μ β) 0 := by
    intro G D hdet hG hD H E hH hE
    have h := (Einstein1915.Nov4.eq19 G D hdet hG hD H E hH hE).1
    refine h.congr_deriv ?_
    simp only [Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
  refine ⟨hpos, fun hneg => ?_⟩
  set D1 := E1
  set E2 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c a b => ΓJ etaM D1 a b c
  have hdet : etaM.det ≠ 0 := by rw [etaM_det]; norm_num
  have hE2 : ∀ σ μ ν, E2 σ μ ν = E2 σ ν μ := fun σ μ ν => ΓJ_symm etaM D1 E1_symm μ ν σ
  have h1 := hpos etaM D1 hdet etaM_symm E1_symm 0 E2 (fun _ _ => rfl) hE2
  have h2 := hneg etaM D1 hdet etaM_symm E1_symm 0 E2 (fun _ _ => rfl) hE2
  have hu := h1.unique h2
  have hz : ∑ α, ∑ μ, ∑ β, ΓJ etaM D1 μ β α * ΓJ etaM D1 μ β α = 0 := by
    simp only [E2] at hu
    linarith
  have h000 := Einstein1915.Nov4.sq_sum_zero3 (f := fun α μ β => ΓJ etaM D1 μ β α) hz 0 0 0
  rw [ΓJ_eta_E1_000] at h000
  norm_num at h000

theorem eq48 : Eq48 := by
  intro G D hdet hG hD
  have h19 := Einstein1915.Nov4.eq19 G D hdet hG hD
  refine ⟨fun H E hH hE => (h19 H E hH hE).1, fun A B hA hB hvar => ?_⟩
  have huniq : ∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ a b, H a b = H b a) → (∀ c a b, E c a b = E c b a) →
      ∑ a, ∑ b, A a b * H a b + ∑ c, ∑ a, ∑ b, B c a b * E c a b
        = ∑ a, ∑ b, (-∑ α, ∑ β, ΓJ G D a β α * ΓJ G D b α β) * H a b
          + ∑ c, ∑ a, ∑ b, ΓJ G D a b c * E c a b := fun H E hH hE =>
    (hvar H E hH hE).unique (h19 H E hH hE).1
  refine ⟨fun a b => ?_, fun c a b => ?_⟩
  · set H0 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun a b => A a b - -∑ α, ∑ β, ΓJ G D a β α * ΓJ G D b α β
    have hH0 : ∀ a b, H0 a b = H0 b a := fun a b => by
      simp only [H0, Matrix.of_apply, hA a b, (h19 0 0 (fun _ _ => rfl) (fun _ _ _ => rfl)).2.1 a b]
    have h := huniq H0 0 hH0 (fun _ _ _ => rfl)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
    have e : ∀ a b, H0 a b * H0 a b
        = A a b * H0 a b - (-∑ α, ∑ β, ΓJ G D a β α * ΓJ G D b α β) * H0 a b := fun a b => by
      rw [← sub_mul]; rfl
    have hz : ∑ a, ∑ b, H0 a b * H0 a b = 0 := by
      simp only [e, Finset.sum_sub_distrib, h, sub_self]
    have := Einstein1915.Nov4.sq_sum_zero2 hz a b
    simp only [H0, Matrix.of_apply, sub_eq_zero] at this
    exact this
  · set E0 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c a b => B c a b - ΓJ G D a b c
    have hE0 : ∀ c a b, E0 c a b = E0 c b a := fun c a b => by
      simp only [E0, hB c a b, ΓJ_symm G D hD a b c]
    have h := huniq 0 E0 (fun _ _ => rfl) hE0
    simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h
    have hz : ∑ c, ∑ a, ∑ b, E0 c a b * E0 c a b = 0 := by
      simp only [E0, sub_mul, Finset.sum_sub_distrib, h, sub_self]
    have := Einstein1915.Nov4.sq_sum_zero3 hz c a b
    simp only [E0, sub_eq_zero] at this
    exact this

/-! ## Along a field: the 1916 objects and those of 4 November 1915 -/

theorem sum3_rev (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  simp only [Fin.sum_univ_four]
  ring

theorem sum3_cyc (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  simp only [Fin.sum_univ_four]
  ring

section Field

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}

theorem gup_inv {y : Pt} (hs : ∀ μ ν, g y μ ν = g y ν μ) (μ ν : Fin 4) : gup (g y) μ ν = (g y)⁻¹ μ ν := by
  rw [gup_apply, Einstein1915.Nov4.inv_symm hs]

theorem gup_inv_mat {y : Pt} (hs : ∀ μ ν, g y μ ν = g y ν μ) : gup (g y) = (g y)⁻¹ := by
  ext μ ν; exact gup_inv hs μ ν

theorem gdu_eq_gd (hU : IsOpen U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) {y : Pt} (hy : y ∈ U)
    (σ μ ν : Fin 4) : gdu g σ y μ ν = gd g σ y μ ν :=
  pd_eq_of_eventuallyEq (by filter_upwards [hU.mem_nhds hy] with z hz using gup_inv (hs z hz) μ ν) σ

theorem gam45_ev (hU : IsOpen U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) {y : Pt} (hy : y ∈ U)
    (μ ν τ : Fin 4) : Gam45 g μ ν τ =ᶠ[𝓝 y] Einstein1915.Nov4.Γ g μ ν τ := by
  filter_upwards [hU.mem_nhds hy] with z hz using gam45_eq_nov4 (hs z hz) μ ν τ

theorem H47a_eq_Lag (hU : IsOpen U) (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hdet : ∀ y ∈ U, (g y).det ≠ 0) {y : Pt} (hy : y ∈ U) :
    H47a g y = Lag g y := by
  rw [Einstein1915.Nov4.Lag_jet hU hC1 hs hdet hy]
  simp only [H47a, gup_inv (hs y hy), gam45_eq_nov4 (hs y hy)]

theorem eqH47a : EqH47a := by
  intro U g hU hC1 hs hdet y hy
  refine ⟨?_, H47a_eq_Lag hU hC1 hs hdet hy⟩
  rw [H47a_eq_Lag hU hC1 hs hdet hy, gup_inv_mat (hs y hy)]
  have h : (fun σ => gdu g σ y) = fun c => gd g c y := by
    funext σ μ ν; exact gdu_eq_gd hU hs hy σ μ ν
  rw [h]
  rfl

variable (hU : IsOpen U) (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
  (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hdet : ∀ y ∈ U, (g y).det ≠ 0)

include hU hC2 in
theorem C2at' {y : Pt} (hy : y ∈ U) (i j : Fin 4) : ContDiffAt ℝ 2 (fun z => g z i j) y :=
  (hC2 i j).contDiffAt (hU.mem_nhds hy)

include hU hC2 hdet in
theorem gup_C2 {x : Pt} (hx : x ∈ U) (μ ν : Fin 4) : ContDiffAt ℝ 2 (fun z => gup (g z) μ ν) x := by
  simp only [gup_apply]
  exact Einstein1915.Nov4.contDiffAt_inv (C2at' hU hC2 hx) (hdet x hx) ν μ

include hU hC2 hdet in
theorem gup_d {x : Pt} (hx : x ∈ U) (μ ν : Fin 4) : DifferentiableAt ℝ (fun z => gup (g z) μ ν) x :=
  (gup_C2 hU hC2 hdet hx μ ν).differentiableAt two_ne_zero

include hU hC2 hdet in
theorem gdu_d {x : Pt} (hx : x ∈ U) (σ μ ν : Fin 4) : DifferentiableAt ℝ (fun z => gdu g σ z μ ν) x :=
  differentiableAt_pd (gup_C2 hU hC2 hdet hx μ ν) σ

include hU hC2 hdet in
theorem Gam45_d {x : Pt} (hx : x ∈ U) (μ ν τ : Fin 4) : DifferentiableAt ℝ (Gam45 g μ ν τ) x := by
  show DifferentiableAt ℝ (fun y => -chr23 g μ ν τ y) x
  exact ((contDiffAt_chr23 (C2at' hU hC2 hx) (hdet x hx) μ ν τ).differentiableAt one_ne_zero).neg

include hU hC2 hdet in
theorem H47a_d {x : Pt} (hx : x ∈ U) : DifferentiableAt ℝ (H47a g) x := by
  show DifferentiableAt ℝ (fun y => ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g y) μ ν * Gam45 g μ β α y * Gam45 g ν α β y) x
  exact DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
    DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
      ((gup_d hU hC2 hdet hx μ ν).fun_mul (Gam45_d hU hC2 hdet hx μ β α)).fun_mul (Gam45_d hU hC2 hdet hx ν α β)

include hU hs in
theorem pd_Gam45 {x : Pt} (hx : x ∈ U) (μ ν τ c : Fin 4) :
    pd (Gam45 g μ ν τ) c x = pd (Einstein1915.Nov4.Γ g μ ν τ) c x :=
  pd_eq_of_eventuallyEq (gam45_ev hU hs hx μ ν τ) c

include hU hs in
theorem row47_eq_L16a {x : Pt} (hx : x ∈ U) (μ ν : Fin 4) : row47 g x μ ν = Einstein1915.Nov4.L16a g μ ν x := by
  simp only [row47, Einstein1915.Nov4.L16a, pd_Gam45 hU hs hx, gam45_eq_nov4 (hs x hx)]

include hU hC2 hs hdet in
theorem pd_H47a {x : Pt} (hx : x ∈ U) (σ : Fin 4) : pd (H47a g) σ x = pd (Lag g) σ x :=
  pd_eq_of_eventuallyEq (by
    filter_upwards [hU.mem_nhds hx] with z hz
      using H47a_eq_Lag hU (Einstein1915.Nov4.C1_of_C2 hU hC2) hs hdet hz) σ

include hU hs in
theorem pd_gdu {x : Pt} (hx : x ∈ U) (α σ μ ν : Fin 4) :
    pd (fun z => gdu g α z μ ν) σ x = pd (fun z => gd g α z μ ν) σ x :=
  pd_eq_of_eventuallyEq (by filter_upwards [hU.mem_nhds hx] with z hz using gdu_eq_gd hU hs hz α μ ν) σ

include hU hC2 hs hdet in
theorem pd_SΓ {x : Pt} (hx : x ∈ U) (σ α : Fin 4) :
    pd (fun z => ∑ μ, ∑ ν, gdu g σ z μ ν * Gam45 g μ ν α z) α x
      = ∑ μ, ∑ ν, pd (fun y => gd g σ y μ ν * Einstein1915.Nov4.Γ g μ ν α y) α x := by
  have hev : (fun z => ∑ μ, ∑ ν, gdu g σ z μ ν * Gam45 g μ ν α z)
      =ᶠ[𝓝 x] fun z => ∑ μ, ∑ ν, gd g σ z μ ν * Einstein1915.Nov4.Γ g μ ν α z := by
    filter_upwards [hU.mem_nhds hx] with z hz
    simp only [gdu_eq_gd hU hs hz, gam45_eq_nov4 (hs z hz)]
  rw [pd_eq_of_eventuallyEq hev]
  exact Einstein1915.Nov4.pd_sum2 (fun μ ν => (Einstein1915.Nov4.gd_d hU hC2 hdet hx σ μ ν).fun_mul
    (Einstein1915.Nov4.Γ_d hU hC2 hdet hx μ ν α)) α

end Field

theorem eq47b : Eq47b := by
  intro U g hU hC2 hs hdet A B hA hB hvar
  have hvar' : ∀ y ∈ U, ∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ μ ν, H μ ν = H ν μ) → (∀ α μ ν, E α μ ν = E α ν μ) →
      HasDerivAt (fun ε : ℝ => LagJ ((g y)⁻¹ + ε • H) (fun α μ ν => gd g α y μ ν + ε * E α μ ν))
        (∑ μ, ∑ ν, A μ ν y * H μ ν + ∑ α, ∑ μ, ∑ ν, B α μ ν y * E α μ ν) 0 := by
    intro y hy H E hH hE
    have h := hvar y hy H E hH hE
    rw [gup_inv_mat (hs y hy)] at h
    simp only [gdu_eq_gd hU hs hy] at h
    exact h
  have h1 := Einstein1915.Nov4.eq18_16a U g hU hC2 hs hdet A B hA hB hvar'
  have hrow : ∀ x ∈ U, ∀ μ ν : Fin 4, ∑ α, pd (B α μ ν) α x - A μ ν x = row47 g x μ ν := fun x hx μ ν => by
    rw [row47_eq_L16a hU hs hx]; exact (h1 x hx μ ν).1
  refine ⟨hrow, fun h1g => ?_⟩
  have hB44 : ∀ x ∈ U, ∀ μ ν, B44 g x μ ν = row47 g x μ ν := fun x hx μ ν =>
    eq47.1 g U x hU hx h1g hs (C2at' hU hC2 hx) μ ν
  constructor
  · intro h x hx μ ν; rw [hB44 x hx, ← hrow x hx]; exact h x hx μ ν
  · intro h x hx μ ν; rw [hrow x hx, ← hB44 x hx]; exact h x hx μ ν

theorem eq805 : Eq805 := by
  intro U g hU hC2 hs hdet x hx
  have hswap : ∀ σ α μ ν, pd (fun z => gdu g σ z μ ν) α x = pd (fun z => gdu g α z μ ν) σ x :=
    fun σ α μ ν => pd2_comm (gup_C2 hU hC2 hdet hx μ ν) σ α
  have hprod : ∀ σ α μ ν, pd (fun z => gdu g σ z μ ν * Gam45 g μ ν α z) α x
      = gdu g σ x μ ν * pd (Gam45 g μ ν α) α x + Gam45 g μ ν α x * pd (fun z => gdu g α z μ ν) σ x :=
    fun σ α μ ν => by
      rw [pd_mul (gdu_d hU hC2 hdet hx σ μ ν) (Gam45_d hU hC2 hdet hx μ ν α), hswap σ α μ ν]
  have hsum : ∀ σ α, pd (fun z => ∑ μ, ∑ ν, gdu g σ z μ ν * Gam45 g μ ν α z) α x
      = ∑ μ, ∑ ν, pd (fun z => gdu g σ z μ ν * Gam45 g μ ν α z) α x := fun σ α =>
    Einstein1915.Nov4.pd_sum2 (fun μ ν => (gdu_d hU hC2 hdet hx σ μ ν).fun_mul (Gam45_d hU hC2 hdet hx μ ν α)) α
  have hchain : ∀ σ, pd (H47a g) σ x
      = ∑ μ, ∑ ν, (-∑ α, ∑ β, Gam45 g μ β α x * Gam45 g ν α β x) * gdu g σ x μ ν
        + ∑ α, ∑ μ, ∑ ν, Gam45 g μ ν α x * pd (fun z => gdu g α z μ ν) σ x := fun σ => by
    rw [pd_H47a hU hC2 hs hdet hx, Einstein1915.Nov4.pd_Lag hU hC2 hs hdet hx σ]
    simp only [gam45_eq_nov4 (hs x hx), gdu_eq_gd hU hs hx, pd_gdu hU hs hx]
  have hid : ∀ σ, ∑ α, pd (fun z => ∑ μ, ∑ ν, gdu g σ z μ ν * Gam45 g μ ν α z) α x - pd (H47a g) σ x
      = ∑ μ, ∑ ν, gdu g σ x μ ν * row47 g x μ ν := fun σ => by
    have h := Einstein1915.Nov4.eq784a_id hU hC2 hs hdet hx σ
    simp only [pd_SΓ hU hC2 hs hdet hx, pd_H47a hU hC2 hs hdet hx, gdu_eq_gd hU hs hx,
      row47_eq_L16a hU hs hx]
    exact h
  refine ⟨hswap, fun σ => ?_, hchain, hid, fun h0 σ => by rw [hid σ]; simp [h0]⟩
  simp only [hsum, hprod, Finset.sum_add_distrib, add_sub_cancel_right, Finset.mul_sum]
  exact sum3_cyc _

theorem eq49 : Eq49 := by
  intro U g hU hC2 hs hdet κ hκ x hx
  have hC1 := Einstein1915.Nov4.C1_of_C2 hU hC2
  have hS : ∀ σ α, DifferentiableAt ℝ (fun z => ∑ μ, ∑ ν, gdu g σ z μ ν * Gam45 g μ ν α z) x := fun σ α =>
    DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
      (gdu_d hU hC2 hdet hx σ μ ν).fun_mul (Gam45_d hU hC2 hdet hx μ ν α)
  have hdiv : ∀ σ, ∑ α, pd (t49 g κ α σ) α x = -(1 / (2 * κ)) * ∑ μ, ∑ ν, gdu g σ x μ ν * row47 g x μ ν := by
    intro σ
    have hpd : ∀ α, pd (t49 g κ α σ) α x = -(1 / (2 * κ)) *
        (pd (fun z => ∑ μ, ∑ ν, gdu g σ z μ ν * Gam45 g μ ν α z) α x
          - (if α = σ then 1 else 0) * pd (H47a g) α x) := by
      intro α
      show pd (fun y => -(1 / (2 * κ)) * (∑ μ, ∑ ν, gdu g σ y μ ν * Gam45 g μ ν α y
        - (if α = σ then 1 else 0) * H47a g y)) α x = _
      rw [pd_const_mul ((hS σ α).fun_sub ((H47a_d hU hC2 hdet hx).const_mul _)),
        pd_sub (hS σ α) ((H47a_d hU hC2 hdet hx).const_mul _), pd_const_mul (H47a_d hU hC2 hdet hx)]
    have hδ : ∑ α, (if α = σ then (1 : ℝ) else 0) * pd (H47a g) α x = pd (H47a g) σ x := by
      simp [Finset.sum_ite_eq']
    rw [Finset.sum_congr rfl (fun α _ => hpd α), ← Finset.mul_sum, Finset.sum_sub_distrib, hδ,
      (eq805 U g hU hC2 hs hdet x hx).2.2.2.1 σ]
  refine ⟨fun α σ => ?_, hdiv, fun h σ => by rw [hdiv σ]; simp [h]⟩
  simp only [t49, t20a, H47a_eq_Lag hU hC1 hs hdet hx, gdu_eq_gd hU hs hx, gam45_eq_nov4 (hs x hx)]
  ring

/-! ## (50) and the mixed form -/

/-- The renaming behind (50) and (20b): Σ g^{μν} Γ^β_{μσ} Γ^α_{νβ} = Σ g^{μν} Γ^α_{μβ} Γ^β_{νσ} (g symmetric). -/
theorem swap50 (P : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (hP : ∀ a b, P a b = P b a) (α σ : Fin 4) :
    ∑ μ, ∑ ν, ∑ β, P μ ν * Γ μ σ β * Γ ν β α = ∑ μ, ∑ ν, ∑ β, P μ ν * Γ μ β α * Γ ν σ β := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun β _ => by
    rw [hP ν μ]; ring

theorem kt49_eq_rhs50 {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hU : IsOpen U)
    (hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (hdet : ∀ y ∈ U, (g y).det ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) {x : Pt} (hx : x ∈ U) (α σ : Fin 4) :
    κ * t49 g κ α σ x = rhs50 g α σ x ∧ rhs50 g α σ x = rhs20b g α σ x := by
  have htr := Einstein1915.Nov4.trace_field hU hC1 hs hdet hx σ α
  have hsw : ∑ μ, ∑ ν, ∑ β, (g x)⁻¹ μ ν * Einstein1915.Nov4.Γ g μ σ β x * Einstein1915.Nov4.Γ g ν β α x
      = ∑ μ, ∑ ν, ∑ β, (g x)⁻¹ μ ν * Einstein1915.Nov4.Γ g μ β α x * Einstein1915.Nov4.Γ g ν σ β x :=
    swap50 (fun a b => (g x)⁻¹ a b) (fun a b c => Einstein1915.Nov4.Γ g a b c x)
      (Einstein1915.Nov4.inv_symm (hs x hx)) α σ
  constructor
  · simp only [t49, rhs50, gdu_eq_gd hU hs hx, gam45_eq_nov4 (hs x hx), gup_inv (hs x hx), htr, ← hsw]
    field_simp
    ring
  · simp only [rhs50, rhs20b, H47a, gup_inv (hs x hx), gam45_eq_nov4 (hs x hx), ← hsw]

theorem sum_h50 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ∑ α, h50 g α y = H47a g y := by
  simp only [h50, H47a]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm

theorem eq50_alg (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (h : ∀ α, lit50 g α α y = rhs50 g α α y) :
    H47a g y = 0 := by
  have hh : ∀ α, h50 g α y = H47a g y := fun α => by
    have := h α
    simp only [lit50, rhs50, ↓reduceIte, mul_one] at this
    linarith
  have h4 := sum_h50 g y
  simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  push_cast at h4
  linarith

/-- The index algebra of the renamed row of p. 806. -/
theorem alg806 (P : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (hP : ∀ a b, P a b = P b a)
    (hΓ : ∀ a b c, Γ a b c = Γ b a c) (σ μ : Fin 4) :
    ∑ α, ∑ ν, ∑ β, P ν β * Γ α β σ * Γ μ ν α = ∑ m, ∑ n, ∑ β, P m n * Γ m β σ * Γ n μ β
    ∧ ∑ α, ∑ ν, ∑ β, P σ β * Γ β α ν * Γ μ ν α = ∑ ν, ∑ α, ∑ β, P ν σ * Γ μ β α * Γ ν α β := by
  constructor
  · have e : ∀ m n β, P m n * Γ m β σ * Γ n μ β = P n m * Γ β m σ * Γ μ n β := fun m n β => by
      rw [hP m n, hΓ m β σ, hΓ n μ β]
    simp only [e]
    exact (sum3_rev _).symm
  · have e : ∀ ν, P ν σ = P σ ν := fun ν => hP ν σ
    simp only [e, Fin.sum_univ_four]
    ring

theorem eqMixed806 : EqMixed806 := by
  intro U g hU hC2 hs hdet x hx
  have hC1 := Einstein1915.Nov4.C1_of_C2 hU hC2
  have hΓs : ∀ a b c, Gam45 g a b c x = Gam45 g b a c x := fun a b c => by
    rw [gam45_eq_nov4 (hs x hx), gam45_eq_nov4 (hs x hx)]
    exact Einstein1915.Nov4.Γ_symm hU hC1 hs hdet hx a b c
  have hPs : ∀ a b, gup (g x) a b = gup (g x) b a := gup_symm (g x) (hs x hx)
  -- (34)
  have h34 : ∀ ν σ α, pd (fun z => gup (g z) ν σ) α x
      = ∑ β, (gup (g x) ν β * Gam45 g α β σ x + gup (g x) σ β * Gam45 g β α ν x) := by
    intro ν σ α
    have h := Einstein1915.Nov4.compat_field hU hC1 hs hdet hx α ν σ
    rw [← gdu_eq_gd hU hs hx] at h
    show gdu g α x ν σ = _
    rw [h]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [gup_inv (hs x hx), gup_inv (hs x hx), gam45_eq_nov4 (hs x hx), gam45_eq_nov4 (hs x hx),
      Einstein1915.Nov4.Γ_symm hU hC1 hs hdet hx β α ν, Einstein1915.Nov4.inv_symm (hs x hx) σ β]
    ring
  -- the first row: the product rule
  have hrow1 : ∀ σ μ, ∑ α, ∑ ν, gup (g x) ν σ * pd (fun z => Gam45 g μ ν α z) α x
      = ∑ α, ∑ ν, pd (fun z => gup (g z) ν σ * Gam45 g μ ν α z) α x
        - ∑ α, ∑ ν, pd (fun z => gup (g z) ν σ) α x * Gam45 g μ ν α x := by
    intro σ μ
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pd_mul (gup_d hU hC2 hdet hx ν σ) (Gam45_d hU hC2 hdet hx μ ν α)]
    ring
  -- "wegen (34)"
  have hrow2 : ∀ σ μ, ∑ α, ∑ ν, pd (fun z => gup (g z) ν σ) α x * Gam45 g μ ν α x
      = ∑ α, ∑ ν, ∑ β, gup (g x) ν β * Gam45 g α β σ x * Gam45 g μ ν α x
        + ∑ α, ∑ ν, ∑ β, gup (g x) σ β * Gam45 g β α ν x * Gam45 g μ ν α x := by
    intro σ μ
    simp only [h34, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
  -- the renaming
  have hdiv : ∀ σ μ, ∑ α, ∑ ν, pd (fun z => gup (g z) ν σ * Gam45 g μ ν α z) α x = div51 g σ μ x := by
    intro σ μ
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ν _ => pd_eq_of_eventuallyEq ?_ α
    filter_upwards [hU.mem_nhds hx] with z hz
    rw [gup_symm (g z) (hs z hz)]
  have halg := fun σ μ => alg806 (fun a b => gup (g x) a b) (fun a b c => Gam45 g a b c x) hPs hΓs σ μ
  have hrow3 : ∀ σ μ, ∑ α, ∑ ν, pd (fun z => gup (g z) ν σ * Gam45 g μ ν α z) α x
        - ∑ α, ∑ ν, ∑ β, gup (g x) ν β * Gam45 g α β σ x * Gam45 g μ ν α x
        - ∑ α, ∑ ν, ∑ β, gup (g x) σ β * Gam45 g β α ν x * Gam45 g μ ν α x
      = div51 g σ μ x
        - ∑ m, ∑ n, ∑ β, gup (g x) m n * Gam45 g m β σ x * Gam45 g n μ β x
        - ∑ ν, ∑ α, ∑ β, gup (g x) ν σ * Gam45 g μ β α x * Gam45 g ν α β x := by
    intro σ μ
    rw [hdiv, (halg σ μ).1, (halg σ μ).2]
  -- the cancellation against (47)
  have hcanc : ∀ σ μ, ∑ ν, gup (g x) ν σ * row47 g x μ ν
      = div51 g σ μ x - ∑ m, ∑ n, ∑ β, gup (g x) m n * Gam45 g m β σ x * Gam45 g n μ β x := by
    intro σ μ
    have e1 : ∑ ν, gup (g x) ν σ * row47 g x μ ν
        = ∑ α, ∑ ν, gup (g x) ν σ * pd (fun z => Gam45 g μ ν α z) α x
          + ∑ ν, ∑ α, ∑ β, gup (g x) ν σ * Gam45 g μ β α x * Gam45 g ν α β x := by
      simp only [row47, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm (f := fun ν α => gup (g x) ν σ * pd (fun z => Gam45 g μ ν α z) α x)]
    rw [e1, hrow1]
    linarith [hrow2 σ μ, hrow3 σ μ]
  refine ⟨h34, hrow1, fun σ μ => by rw [hrow2]; ring, hrow3, hcanc, fun κ hκ => ?_⟩
  have hk := fun a b => (kt49_eq_rhs50 hU hC1 hs hdet hκ hx a b).1
  have htr : κ * ∑ α, t49 g κ α α x = H47a g x := by
    rw [Finset.mul_sum]
    simp only [hk, rhs50, ↓reduceIte, Finset.sum_sub_distrib]
    have e : ∑ α, ∑ μ, ∑ ν, ∑ β, gup (g x) μ ν * Gam45 g μ β α x * Gam45 g ν α β x = H47a g x := by
      simpa only [h50] using sum_h50 g x
    rw [e]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨fun σ μ => ?_, htr⟩
  have e : κ * (t49 g κ σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * ∑ α, t49 g κ α α x)
      = κ * t49 g κ σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * (κ * ∑ α, t49 g κ α α x) := by ring
  rw [e, htr, hk σ μ, rhs50]
  ring

theorem eq51 : Eq51 := by
  have part1 : ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
      (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
      (∀ y ∈ U, (g y).det ≠ 0) → ∀ κ : ℝ, κ ≠ 0 → ∀ x ∈ U,
      ((∀ σ μ, div51 g σ μ x = -κ * (t49 g κ σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * ∑ α, t49 g κ α α x))
        ↔ ∀ μ ν, row47 g x μ ν = 0) := by
    intro U g hU hC2 hs hdet κ hκ x hx
    have hm := eqMixed806 U g hU hC2 hs hdet x hx
    have hrel : ∀ σ μ, ∑ ν, gup (g x) ν σ * row47 g x μ ν
        = div51 g σ μ x + κ * (t49 g κ σ μ x - 1 / 2 * (if σ = μ then 1 else 0) * ∑ α, t49 g κ α α x) := by
      intro σ μ
      rw [hm.2.2.2.2.1 σ μ, ← (hm.2.2.2.2.2 κ hκ).1 σ μ]
      ring
    constructor
    · intro h μ l
      have h0 : ∀ σ, ∑ ν, gup (g x) ν σ * row47 g x μ ν = 0 := fun σ => by rw [hrel, h σ μ]; ring
      have hsum : ∑ σ, g x l σ * ∑ ν, gup (g x) ν σ * row47 g x μ ν = row47 g x μ l := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have e : ∀ ν, ∑ σ, g x l σ * (gup (g x) ν σ * row47 g x μ ν)
            = (∑ σ, g x l σ * gup (g x) ν σ) * row47 g x μ ν := fun ν => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ => by ring
        simp only [e, g_gup (g x) (hdet x hx), ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
      rw [← hsum]
      simp [h0]
    · intro h σ μ
      have h0 : ∑ ν, gup (g x) ν σ * row47 g x μ ν = 0 := by simp [h]
      rw [hrel] at h0
      linarith
  refine ⟨part1, fun U g hU hC2 hs κ hκ => ?_⟩
  have hdet1 : ∀ x ∈ U, sqrtg g x = 1 → (g x).det ≠ 0 := fun x _ h1 h0 => by
    simp [sqrtg, h0] at h1
  constructor
  · intro h x hx
    have hU1 : ∀ z ∈ U, sqrtg g z = 1 := fun z hz => (h z hz).2
    have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => hdet1 y hy (hU1 y hy)
    refine ⟨fun μ ν => ?_, (h x hx).2⟩
    rw [eq47.1 g U x hU hx hU1 hs (C2at' hU hC2 hx) μ ν]
    exact (part1 U g hU hC2 hs hdet κ hκ x hx).1 (h x hx).1 μ ν
  · intro h x hx
    have hU1 : ∀ z ∈ U, sqrtg g z = 1 := fun z hz => (h z hz).2
    have hdet : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => hdet1 y hy (hU1 y hy)
    refine ⟨(part1 U g hU hC2 hs hdet κ hκ x hx).2 fun μ ν => ?_, (h x hx).2⟩
    rw [← eq47.1 g U x hU hx hU1 hs (C2at' hU hC2 hx) μ ν]
    exact (h x hx).1 μ ν

/-! ## The squeeze `sqz`: Γ of a substitution of K₀, and t^α_σ no tensor -/

section Squeeze

open Einstein1915.Nov18 (eta4)

theorem sqz_apply (x : Pt) : sqz x = ![Real.exp (x 3) * x 0, Real.exp (-x 3) * x 1, x 2, x 3] := rfl

theorem sqz_symm_apply (x : Pt) : sqz.symm x = ![Real.exp (-x 3) * x 0, Real.exp (x 3) * x 1, x 2, x 3] := rfl

theorem sqz_smooth : ContDiff ℝ ∞ sqz := by
  refine contDiff_pi.2 fun i => ?_
  simp only [sqz_apply]
  fin_cases i <;> simp <;> fun_prop

theorem sqz_symm_smooth : ContDiff ℝ ∞ sqz.symm := by
  refine contDiff_pi.2 fun i => ?_
  simp only [sqz_symm_apply]
  fin_cases i <;> simp <;> fun_prop

theorem pd_exp1 (c : Fin 4) (w : Pt) :
    pd (fun z : Pt => Real.exp (z 3)) c w = if c = 3 then Real.exp (w 3) else 0 := by
  simpa using pd_expk 1 c w

theorem pd_expm1 (c : Fin 4) (w : Pt) :
    pd (fun z : Pt => Real.exp (-z 3)) c w = if c = 3 then -Real.exp (-w 3) else 0 := by
  simpa using pd_expk (-1) c w

theorem pd_expx0 (c : Fin 4) (w : Pt) :
    pd (fun z : Pt => Real.exp (z 3) * z 0) c w
      = Real.exp (w 3) * (if 0 = c then 1 else 0) + w 0 * (if c = 3 then Real.exp (w 3) else 0) := by
  rw [pd_mul (by fun_prop) (differentiableAt_apply 0 _), pd_exp1, pd_coord']

theorem pd_expx1 (c : Fin 4) (w : Pt) :
    pd (fun z : Pt => Real.exp (-z 3) * z 1) c w
      = Real.exp (-w 3) * (if 1 = c then 1 else 0) + w 1 * (if c = 3 then -Real.exp (-w 3) else 0) := by
  rw [pd_mul (by fun_prop) (differentiableAt_apply 1 _), pd_expm1, pd_coord']

theorem exp_mul_exp_neg (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp

theorem exp_neg_mul_exp (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp

theorem exp_mul_exp_neg_mul (x c : ℝ) : Real.exp x * (Real.exp (-x) * c) = c := by
  rw [← mul_assoc, exp_mul_exp_neg, one_mul]

theorem exp_neg_mul_exp_mul (x c : ℝ) : Real.exp (-x) * (Real.exp x * c) = c := by
  rw [← mul_assoc, exp_neg_mul_exp, one_mul]

/-- ∂x′/∂x of `sqz`. -/
noncomputable def jacS (z : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.exp (z 3), 0, 0, Real.exp (z 3) * z 0; 0, Real.exp (-z 3), 0, -(Real.exp (-z 3) * z 1);
    0, 0, 1, 0; 0, 0, 0, 1]

/-- Its inverse. -/
noncomputable def jacSinv (z : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.exp (-z 3), 0, 0, -z 0; 0, Real.exp (z 3), 0, z 1; 0, 0, 1, 0; 0, 0, 0, 1]

theorem jac_sqz (z : Pt) : jac sqz z = jacS z := by
  ext σ ν
  fin_cases σ
  · show pd (fun y : Pt => Real.exp (y 3) * y 0) ν z = _
    rw [pd_expx0]; fin_cases ν <;> simp [jacS]; ring
  · show pd (fun y : Pt => Real.exp (-y 3) * y 1) ν z = _
    rw [pd_expx1]; fin_cases ν <;> simp [jacS]; ring
  · show pd (fun y : Pt => y 2) ν z = _
    rw [pd_coord']; fin_cases ν <;> simp [jacS]
  · show pd (fun y : Pt => y 3) ν z = _
    rw [pd_coord']; fin_cases ν <;> simp [jacS]

theorem jacS_det (z : Pt) : (jacS z).det = 1 := by
  have ht : (jacS z).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [jacS] at hij ⊢
  rw [Matrix.det_of_isUpperTriangular ht, Fin.prod_univ_four]
  simp [jacS, exp_mul_exp_neg]

theorem jac_sqz_inv (z : Pt) : (jac sqz z)⁻¹ = jacSinv z := by
  rw [jac_sqz]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacS, jacSinv, Matrix.mul_apply, Fin.sum_univ_four, exp_mul_exp_neg, exp_neg_mul_exp]

/-- ∂/∂x_c of the entry (κ, μ) of `jacS`: the second derivatives of `sqz`. -/
noncomputable def sqzD (κ μ c : Fin 4) (w : Pt) : ℝ :=
  if κ = 0 then !![0, 0, 0, Real.exp (w 3); 0, 0, 0, 0; 0, 0, 0, 0; Real.exp (w 3), 0, 0, Real.exp (w 3) * w 0] μ c
  else if κ = 1 then
    !![0, 0, 0, 0; 0, 0, 0, -Real.exp (-w 3); 0, 0, 0, 0; 0, -Real.exp (-w 3), 0, Real.exp (-w 3) * w 1] μ c
  else 0

theorem pd_jacS (κ μ c : Fin 4) (w : Pt) : pd (fun y => jacS y κ μ) c w = sqzD κ μ c w := by
  fin_cases κ <;> fin_cases μ <;> fin_cases c <;>
    simp [jacS, sqzD, pd_exp1, pd_expm1, pd_expx0, pd_expx1, pd_neg, pd_const'] <;> ring

theorem pd_sqz_comp (κ μ : Fin 4) : pd (fun y => sqz y κ) μ = fun y => jacS y κ μ := by
  funext y
  have := congrFun (congrFun (jac_sqz y) κ) μ
  simpa only [jac, of_apply] using this

/-! ### Γ of `flatPull φ`: minus the second derivatives of φ through (∂φ/∂x)⁻¹ -/

theorem eta4_inv : (eta4 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ = eta4 := by
  refine Matrix.inv_eq_right_inv ?_
  rw [eta4, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  arith_congr; funext i; fin_cases i <;> simp

theorem g3_inv_eq (J : Matrix (Fin 4) (Fin 4) ℝ) : (g3 J)⁻¹ = J⁻¹ * eta4 * J⁻¹ᵀ := by
  rw [g3_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, eta4_inv, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

theorem gup_g3 (J : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    gup (g3 J) μ ν = ∑ k, J⁻¹ ν k * eta4 k k * J⁻¹ μ k := by
  rw [gup_apply, g3_inv_eq, Matrix.mul_apply]
  simp only [eta4, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply_eq]

theorem gup_g3_contract {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : J.det ≠ 0) (τ κ : Fin 4) :
    ∑ α, gup (g3 J) τ α * (eta4 κ κ * J κ α) = J⁻¹ τ κ := by
  have hJJ : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ)
  have h1 : ∀ k, ∑ α, J κ α * J⁻¹ α k = if κ = k then 1 else 0 := fun k => by
    have := congrFun (congrFun hJJ κ) k
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  calc ∑ α, gup (g3 J) τ α * (eta4 κ κ * J κ α)
      = ∑ k, (∑ α, J κ α * J⁻¹ α k) * (eta4 k k * J⁻¹ τ k * eta4 κ κ) := by
        simp only [gup_g3, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => by ring
    _ = J⁻¹ τ κ := by
        simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        linear_combination J⁻¹ τ κ * eta4_sq κ

/-- [μν, α] of `flatPull φ` is Σ_κ ε_κ (∂²φ_κ/∂x_μ∂x_ν)(∂φ_κ/∂x_α), φ C² at the point. -/
theorem br_flatPull {φ : Pt → Pt} {z : Pt} (hφ : ∀ κ, ContDiffAt ℝ 2 (fun y => φ y κ) z) (μ ν α : Fin 4) :
    br (flatPull φ) μ ν α z = ∑ κ, eta4 κ κ * pd2 (fun y => φ y κ) μ ν z * jac φ z κ α := by
  have hdf : ∀ κ a, DifferentiableAt ℝ (pd (fun y => φ y κ) a) z := fun κ a => differentiableAt_pd (hφ κ) a
  have hd : ∀ a b c, pd (fun y => flatPull φ y a b) c z = ∑ κ, eta4 κ κ *
      (pd (fun y => φ y κ) a z * pd2 (fun y => φ y κ) b c z
        + pd (fun y => φ y κ) b z * pd2 (fun y => φ y κ) a c z) := by
    intro a b c
    have hfun : (fun y => flatPull φ y a b)
        = fun y => ∑ κ, eta4 κ κ * pd (fun y => φ y κ) a y * pd (fun y => φ y κ) b y := by
      funext y; simp only [flatPull, g3, jac, of_apply]
    have hterm : ∀ κ, pd (fun y => eta4 κ κ * pd (fun y => φ y κ) a y * pd (fun y => φ y κ) b y) c z
        = eta4 κ κ * (pd (fun y => φ y κ) a z * pd2 (fun y => φ y κ) b c z
          + pd (fun y => φ y κ) b z * pd2 (fun y => φ y κ) a c z) := fun κ => by
      rw [pd_mul (f := fun y => eta4 κ κ * pd (fun y => φ y κ) a y) (h := pd (fun y => φ y κ) b)
          ((hdf κ a).const_mul _) (hdf κ b) c,
        pd_const_mul (f := pd (fun y => φ y κ) a) (hdf κ a) _ c]
      simp only [pd2]; ring
    rw [hfun, pd_sum (F := fun κ y => eta4 κ κ * pd (fun y => φ y κ) a y * pd (fun y => φ y κ) b y)
      (fun κ => ((hdf κ a).const_mul _).mul (hdf κ b)) c]
    simp only [hterm]
  simp only [br, hd, jac, of_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [pd2_comm (hφ κ) α ν, pd2_comm (hφ κ) α μ, pd2_comm (hφ κ) ν μ]
  ring

/-- {μν, τ} of `flatPull φ` is Σ_κ ((∂φ/∂x)⁻¹)_{τκ} ∂²φ_κ/∂x_μ∂x_ν: Γ^τ_{μν} of (45) measures the second derivatives
of the substitution, as the footnote of p. 802 says. -/
theorem chr23_flatPull {φ : Pt → Pt} {z : Pt} (hφ : ∀ κ, ContDiffAt ℝ 2 (fun y => φ y κ) z)
    (hJ : (jac φ z).det ≠ 0) (μ ν τ : Fin 4) :
    chr23 (flatPull φ) μ ν τ z = ∑ κ, (jac φ z)⁻¹ τ κ * pd2 (fun y => φ y κ) μ ν z := by
  simp only [chr23, br_flatPull hφ]
  simp only [flatPull, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← gup_g3_contract hJ τ κ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => by ring

/-- Γ^τ_{μν} of `flatPull sqz` (Lean's indices): Γ⁰₀₃ = Γ⁰₃₀ = −1, Γ⁰₃₃ = −x₀, Γ¹₁₃ = Γ¹₃₁ = 1, Γ¹₃₃ = −x₁. -/
noncomputable def gamS (μ ν τ : Fin 4) (z : Pt) : ℝ :=
  if τ = 0 then !![0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0; -1, 0, 0, -z 0] μ ν
  else if τ = 1 then !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 1, 0, -z 1] μ ν else 0

theorem sqz_C2 (z : Pt) (κ : Fin 4) : ContDiffAt ℝ 2 (fun y => sqz y κ) z :=
  ((contDiff_pi.1 sqz_smooth κ).of_le (by norm_num)).contDiffAt

theorem jac_sqz_det (z : Pt) : (jac sqz z).det = 1 := by rw [jac_sqz, jacS_det]

theorem gam_sqz (μ ν τ : Fin 4) (z : Pt) : Gam45 (flatPull sqz) μ ν τ z = gamS μ ν τ z := by
  rw [Gam45, chr23_flatPull (sqz_C2 z) (by rw [jac_sqz_det]; norm_num), jac_sqz_inv]
  simp only [pd2, pd_sqz_comp, pd_jacS]
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;>
    simp [jacSinv, sqzD, gamS, Fin.sum_univ_four, exp_mul_exp_neg, exp_neg_mul_exp, exp_mul_exp_neg_mul,
      exp_neg_mul_exp_mul]

theorem sqzG_eq (z : Pt) : flatPull sqz z = g3 (jacS z) := by rw [flatPull, jac_sqz]

theorem jacS_smooth (κ μ : Fin 4) : ContDiff ℝ ∞ (fun z => jacS z κ μ) := by
  fin_cases κ <;> fin_cases μ <;> simp [jacS] <;> fun_prop

theorem sqzG_smooth (μ ν : Fin 4) : ContDiff ℝ ∞ (fun z => flatPull sqz z μ ν) := by
  have h : (fun z => flatPull sqz z μ ν) = fun z => ∑ k, eta4 k k * jacS z k μ * jacS z k ν := by
    funext z; simp only [sqzG_eq, g3, of_apply]
  rw [h]
  exact ContDiff.sum fun k _ => (contDiff_const.mul (jacS_smooth k μ)).mul (jacS_smooth k ν)

theorem sqzG_symm (z : Pt) (μ ν : Fin 4) : flatPull sqz z μ ν = flatPull sqz z ν μ := by
  simp only [flatPull, g3, of_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem sqzG_det (z : Pt) : (flatPull sqz z).det = -1 := by
  rw [show flatPull sqz z = g3 (jac sqz z) from rfl, g3_det, jac_sqz_det]; norm_num

theorem sqrtg_sqz (z : Pt) : sqrtg (flatPull sqz) z = 1 := by
  simp [sqrtg, sqzG_det]

theorem gup_sqz33 (z : Pt) : gup (flatPull sqz z) 3 3 = 1 := by
  rw [show flatPull sqz z = g3 (jac sqz z) from rfl, gup_g3, jac_sqz_inv]
  simp [jacSinv, Fin.sum_univ_four, eta4]

theorem H_sqz (z : Pt) : H47a (flatPull sqz) z = 2 := by
  simp only [H47a, gam_sqz]
  simp [gamS, Fin.sum_univ_four, gup_sqz33]
  norm_num

theorem h50_sqz (α : Fin 4) (z : Pt) : h50 (flatPull sqz) α z = if α = 0 ∨ α = 1 then 1 else 0 := by
  simp only [h50, gam_sqz]
  fin_cases α <;> simp [gamS, Fin.sum_univ_four, gup_sqz33]

theorem rhs50_sqz33 (z : Pt) : rhs50 (flatPull sqz) 3 3 z = 1 := by
  simp only [rhs50, gam_sqz, H_sqz]
  simp [gamS]

theorem t49_sqz33 {κ : ℝ} (hκ : κ ≠ 0) (z : Pt) : t49 (flatPull sqz) κ 3 3 z = 1 / κ := by
  have h := (kt49_eq_rhs50 isOpen_univ (fun μ ν => ((sqzG_smooth μ ν).of_le (by norm_num)).contDiffOn)
    (fun y _ => sqzG_symm y) (fun y _ => by rw [sqzG_det]; norm_num) hκ (Set.mem_univ z) 3 3).1
  rw [rhs50_sqz33] at h
  rw [eq_div_iff hκ, mul_comm]
  exact h

theorem t49_flat (κ : ℝ) (α σ : Fin 4) (z : Pt) : t49 flatMetric κ α σ z = 0 := by
  simp [t49, H47a, gam_flat]

theorem row47_flat (z : Pt) (μ ν : Fin 4) : row47 flatMetric z μ ν = 0 := by
  simp [row47, gam_flat, pd_const']

theorem sqz_law (z : Pt) : flatPull sqz (sqz.symm z) = Matrix.of (cov2 (jac sqz.symm z) (flatMetric z)) := by
  have h := eq46K1_field sqz.symm (sqz_symm_smooth.of_le (by norm_num))
    (by rw [Equiv.symm_symm]; exact sqz_smooth.of_le (by norm_num)) z
  rw [Equiv.symm_symm] at h
  exact h.symm

theorem B44_sqz (w : Pt) (μ ν : Fin 4) : B44 (flatPull sqz) w μ ν = 0 := by
  obtain ⟨z, rfl⟩ := sqz.symm.surjective w
  rw [eq44Tensor flatMetric (flatPull sqz) sqz.symm z (sqz_symm_smooth.of_le (by norm_num))
    (by rw [Equiv.symm_symm]; exact sqz_smooth.of_le (by norm_num)) sqz_law
    (fun _ _ => contDiff_const) flat_symm det_flat μ ν]
  simp [cov2, B44_flat]

theorem row47_sqz (z : Pt) (μ ν : Fin 4) : row47 (flatPull sqz) z μ ν = 0 := by
  rw [← eq47.1 (flatPull sqz) Set.univ z isOpen_univ (Set.mem_univ z) (fun w _ => sqrtg_sqz w)
    (fun w _ => sqzG_symm w) (fun a b => ((sqzG_smooth a b).of_le (by norm_num)).contDiffAt) μ ν]
  exact B44_sqz z μ ν

end Squeeze

theorem eq50 : Eq50 := by
  refine ⟨fun U g hU hC1 hs hdet κ hκ x hx α σ => kt49_eq_rhs50 hU hC1 hs hdet hκ hx α σ, eq50_alg,
    fun z α h => ?_⟩
  simp only [lit50, rhs50, ↓reduceIte] at h
  have h' : h50 (flatPull sqz) α z = H47a (flatPull sqz) z := by linarith
  rw [h50_sqz, H_sqz] at h'
  split_ifs at h' <;> norm_num at h'

theorem eqNoTensor : EqNoTensor := by
  refine ⟨sqz_smooth, sqz_symm_smooth, jac_sqz_det, sqz_law, sqrtg_flat, sqrtg_sqz, row47_flat, row47_sqz,
    fun κ hκ => ⟨fun z α σ => t49_flat κ α σ z, t49_sqz33 hκ, fun h => ?_⟩⟩
  have h1 := h (sqz 0) 3 3
  rw [Equiv.symm_apply_apply, t49_sqz33 hκ] at h1
  simp [mixed2, t49_flat] at h1
  exact hκ h1

/-! ## The constrained reading of (47a) -/

theorem sum_single (M : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    ∑ i, ∑ j, M i j * (if i = μ ∧ j = ν then 1 else 0) = M μ ν := by
  rw [Finset.sum_eq_single μ (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi]) (by simp)]
  rw [Finset.sum_eq_single ν (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem sum_single' (M : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) :
    ∑ i, ∑ j, M i j * (if j = μ ∧ i = ν then 1 else 0) = M ν μ := by
  rw [Finset.sum_eq_single ν (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi]) (by simp)]
  rw [Finset.sum_eq_single μ (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The pair test h = c(e_{μν} + e_{νμ}) − d(e_{ab} + e_{ba}). -/
noncomputable def pairTest (c d : ℝ) (μ ν a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => c * ((if i = μ ∧ j = ν then 1 else 0) + (if j = μ ∧ i = ν then 1 else 0))
    - d * ((if i = a ∧ j = b then 1 else 0) + (if j = a ∧ i = b then 1 else 0))

theorem pairTest_symm (c d : ℝ) (μ ν a b i j : Fin 4) : pairTest c d μ ν a b i j = pairTest c d μ ν a b j i := by
  simp only [pairTest, Matrix.of_apply]; ring

theorem sum_pairTest (M : Matrix (Fin 4) (Fin 4) ℝ) (c d : ℝ) (μ ν a b : Fin 4) :
    ∑ i, ∑ j, M i j * pairTest c d μ ν a b i j = c * (M μ ν + M ν μ) - d * (M a b + M b a) := by
  have e : ∀ i j, M i j * pairTest c d μ ν a b i j
      = c * (M i j * (if i = μ ∧ j = ν then 1 else 0)) + c * (M i j * (if j = μ ∧ i = ν then 1 else 0))
        - d * (M i j * (if i = a ∧ j = b then 1 else 0)) - d * (M i j * (if j = a ∧ i = b then 1 else 0)) :=
    fun i j => by simp only [pairTest, Matrix.of_apply]; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_single, sum_single']
  ring

theorem eqConstrained : EqConstrained := by
  refine ⟨fun G h hdet hs => ?_, fun G E hdet hs hE => ?_, ?_⟩
  · have hF : ∀ i j, DifferentiableAt ℝ (fun ε : ℝ => (G⁻¹ + ε • h) i j) 0 := fun i j => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    have hd : ∀ i j, HasDerivAt (fun ε : ℝ => (G⁻¹ + ε • h) i j) (h i j) 0 := fun i j => by
      simpa [Matrix.add_apply, Matrix.smul_apply] using ((hasDerivAt_id (0 : ℝ)).mul_const (h i j)).const_add (G⁻¹ i j)
    have hBG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hdet)
    have hadj : (G⁻¹).adjugate = (G⁻¹).det • G := by
      calc (G⁻¹).adjugate = (G⁻¹).adjugate * (G⁻¹ * G) := by rw [hBG, Matrix.mul_one]
        _ = ((G⁻¹).adjugate * G⁻¹) * G := by rw [Matrix.mul_assoc]
        _ = (G⁻¹).det • G := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    refine (hasFDerivAt_det hF).hasDerivAt.congr_deriv ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_smul,
      add_zero, hadj, Matrix.smul_apply]
    have hd1 : ∀ i j, fderiv ℝ (fun ε : ℝ => (G⁻¹ + ε • h) i j) 0 1 = h i j := fun i j => (hd i j).deriv
    simp only [hd1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]; ring
  · constructor
    · intro hT
      have hne : ∃ a b, G a b ≠ 0 := by
        by_contra hc
        simp only [not_exists, ne_eq, not_not] at hc
        apply hdet
        have : G = 0 := by ext a b; exact hc a b
        rw [this, Matrix.det_zero]
      obtain ⟨a, b, hab⟩ := hne
      refine ⟨E a b / G a b, fun μ ν => ?_⟩
      have h1 := hT (pairTest (G a b) (G μ ν) μ ν a b) (pairTest_symm _ _ μ ν a b)
        (by rw [sum_pairTest, hs ν μ, hs b a]; ring)
      rw [sum_pairTest, hE ν μ, hE b a] at h1
      field_simp
      linarith
    · rintro ⟨c, hc⟩ h _ h0
      have e : ∑ μ, ∑ ν, E μ ν * h μ ν = c * ∑ μ, ∑ ν, G μ ν * h μ ν := by
        simp only [hc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
      rw [e, h0, mul_zero]
  · have hB : ∀ z μ ν, row47 uG z μ ν = 3 * uG z μ ν := fun z μ ν => by
      rw [← eq47.1 uG Set.univ z isOpen_univ (Set.mem_univ z) (fun w _ => sqrtg_uG w) (fun w _ => uG_symm w)
        (fun a b => ((uG_smooth a b).of_le (by norm_num)).contDiffAt) μ ν, B44_uG]
    refine ⟨uG, uG_smooth, uG_symm, sqrtg_uG, fun z => ⟨fun h _ h0 => ?_, 1, 1, ?_⟩⟩
    · have e : ∑ μ, ∑ ν, row47 uG z μ ν * h μ ν = 3 * ∑ μ, ∑ ν, uG z μ ν * h μ ν := by
        simp only [hB, Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
      rw [e, h0, mul_zero]
    · rw [hB]
      simp [uG, (Real.exp_pos _).ne']

/-! ## (49) where √−g = 1 in any system -/

theorem eq49Unimodular : Eq49Unimodular := by
  intro g g' e U κ he he' hg' hC hs hd hU hB hU1 hκ y hy σ
  have he2 : ContDiff ℝ 2 e := he.of_le (by norm_num)
  have he2' : ContDiff ℝ 2 e.symm := he'.of_le (by norm_num)
  set V := e.symm ⁻¹' U with hV
  have hVo : IsOpen V := hU.preimage (he'.continuous)
  have hyV : e y ∈ V := by simp [hV, hy]
  have hV1 : ∀ w ∈ V, sqrtg g' w = 1 := fun w hw => by
    have := hU1 (e.symm w) hw
    rwa [e.apply_symm_apply] at this
  have hs' : ∀ w μ ν, g' w μ ν = g' w ν μ := fun w α β => by
    rw [g'_apply he2 he2' hg', g'_apply he2 he2' hg', Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun κ _ => by rw [hs (e.symm w) ν κ]; ring
  have hg'C : ∀ α β, ContDiff ℝ 2 (fun w => g' w α β) := fun α β => by
    have h : (fun w => g' w α β)
        = fun w => ∑ κ, ∑ ν, jac e.symm w κ α * jac e.symm w ν β * g (e.symm w) κ ν :=
      funext fun w => g'_apply he2 he2' hg' w α β
    rw [h]
    exact ContDiff.sum fun κ _ => ContDiff.sum fun ν _ =>
      ((jac_contDiff2 he' κ α).mul (jac_contDiff2 he' ν β)).mul ((hC κ ν).comp he2')
  have hdet' : ∀ w ∈ V, (g' w).det ≠ 0 := fun w hw h0 => by
    have := hV1 w hw
    simp [sqrtg, h0] at this
  have hrow : ∀ μ ν, row47 g' (e y) μ ν = 0 := fun μ ν => by
    rw [← eq47.1 g' V (e y) hVo hyV hV1 (fun w _ => hs' w) (fun a b => (hg'C a b).contDiffAt) μ ν,
      eq44Tensor g g' e y he he' hg' hC hs hd μ ν]
    simp [cov2, hB y hy]
  exact (eq49 V g' hVo (fun a b => (hg'C a b).contDiffOn) (fun w _ => hs' w) hdet' κ hκ (e y) hyV).2.2 hrow σ

/-! ## (49a): the Leibniz rule and the divergence theorem on a box -/

section Box

open MeasureTheory

/-- v ↦ (v, 0), the derivative of y ↦ (y, s) (Lean's `Fin.snoc`). -/
noncomputable def snocL : (Fin 3 → ℝ) →L[ℝ] Pt :=
  ContinuousLinearMap.pi fun j => Fin.lastCases (motive := fun _ => (Fin 3 → ℝ) →L[ℝ] ℝ) 0
    (fun i => ContinuousLinearMap.proj i) j

theorem snocL_apply (v : Fin 3 → ℝ) : snocL v = (Fin.snoc v 0 : Pt) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [snocL, ContinuousLinearMap.pi_apply, Fin.lastCases_last, Fin.snoc_last,
      _root_.zero_apply]
  | cast i => simp [snocL]

theorem hasFDerivAt_snoc (s : ℝ) (y : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ => (Fin.snoc y s : Pt)) snocL y := by
  refine hasFDerivAt_pi'.2 fun j => ?_
  induction j using Fin.lastCases with
  | last =>
    have h : (ContinuousLinearMap.proj (Fin.last 3)).comp snocL = (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) :=
      ContinuousLinearMap.ext fun v => by
        simp only [snocL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.pi_apply, Fin.lastCases_last, _root_.zero_apply]
    rw [h]
    simp only [Fin.snoc_last]
    exact hasFDerivAt_const s y
  | cast i =>
    have h : (ContinuousLinearMap.proj (Fin.castSucc i)).comp snocL = ContinuousLinearMap.proj i :=
      ContinuousLinearMap.ext fun v => by simp [snocL]
    rw [h]
    simp only [Fin.snoc_castSucc]
    exact hasFDerivAt_apply i y

theorem last3 : (Fin.last 3 : Fin 4) = 3 := rfl

theorem castSucc_ne3 (i : Fin 3) : (Fin.castSucc i : Fin 4) ≠ 3 := by
  rw [← last3]; exact Fin.castSucc_ne_last i

theorem hasDerivAt_snoc (y : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (Fin.snoc y s : Pt)) (Pi.single 3 1) s := by
  refine hasDerivAt_pi.2 fun j => ?_
  induction j using Fin.lastCases with
  | last =>
    simp only [last3, Pi.single_eq_same]
    exact hasDerivAt_id' s
  | cast i =>
    simp only [Fin.snoc_castSucc, Pi.single_eq_of_ne (castSucc_ne3 i)]
    exact hasDerivAt_const s _

theorem snoc_single (i : Fin 3) : (Fin.snoc (Pi.single i 1 : Fin 3 → ℝ) 0 : Pt) = Pi.single i.castSucc 1 := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [Fin.snoc_last, Pi.single_apply, (Fin.castSucc_ne_last i).symm, ↓reduceIte]
  | cast k => simp [Pi.single_apply, Fin.castSucc_inj]

theorem eq49a : Eq49a := by
  intro t W a b s₀ r hab hr hW hC hin hdiv
  have hP : Continuous (fun q : (Fin 3 → ℝ) × ℝ => (Fin.snoc q.1 q.2 : Pt)) := by
    refine continuous_pi fun j => ?_
    induction j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact continuous_snd
    | cast i => simp only [Fin.snoc_castSucc]; exact (continuous_apply i).comp continuous_fst
  have hPy : ∀ s, Continuous (fun y : Fin 3 → ℝ => (Fin.snoc y s : Pt)) := fun s =>
    hP.comp (continuous_id.prodMk continuous_const)
  have hdt : ∀ α, ∀ p ∈ W, DifferentiableAt ℝ (t α) p := fun α p hp =>
    ((hC α).differentiableOn one_ne_zero p hp).differentiableAt (hW.mem_nhds hp)
  have hpdc : ∀ α c, ContinuousOn (fun p => pd (t α) c p) W := fun α c =>
    ((hC α).continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const
  have htc : ∀ α, ContinuousOn (t α) W := fun α => (hC α).continuousOn
  have hs₀ : s₀ ∈ Set.Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
  have hslice : ∀ f : Pt → ℝ, ContinuousOn f W → ∀ s ∈ Set.Icc (s₀ - r) (s₀ + r),
      ContinuousOn (fun y => f (Fin.snoc y s : Pt)) (Set.Icc a b) := fun f hf s hs =>
    hf.comp (hPy s).continuousOn fun y hy => hin y hy s hs
  -- the Leibniz rule, with a bound for ∂t⁴/∂x₄ on the compact slab
  set K := (fun q : (Fin 3 → ℝ) × ℝ => (Fin.snoc q.1 q.2 : Pt)) '' (Set.Icc a b ×ˢ Set.Icc (s₀ - r) (s₀ + r))
    with hKdef
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hP
  have hKW : K ⊆ W := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact hin q.1 hq1 q.2 hq2
  obtain ⟨C, hCb⟩ := hK.exists_bound_of_continuousOn ((hpdc 3 3).mono hKW)
  have hball : Set.Ioo (s₀ - r) (s₀ + r) ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hIoo : ∀ s ∈ Set.Ioo (s₀ - r) (s₀ + r), s ∈ Set.Icc (s₀ - r) (s₀ + r) :=
    fun s hs => Set.Ioo_subset_Icc_self hs
  have hL := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Icc a b))
    (F := fun s y => t 3 (Fin.snoc y s : Pt)) (F' := fun s y => pd (t 3) 3 (Fin.snoc y s : Pt))
    (bound := fun _ => C) hball
    (Filter.eventually_of_mem hball fun s hs =>
      (hslice _ (htc 3) s (hIoo s hs)).aestronglyMeasurable measurableSet_Icc)
    ((hslice _ (htc 3) s₀ hs₀).integrableOn_compact isCompact_Icc)
    ((hslice _ (hpdc 3 3) s₀ hs₀).aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy s hs =>
      hCb _ ⟨(y, s), ⟨hy, hIoo s hs⟩, rfl⟩)
    (continuousOn_const.integrableOn_compact isCompact_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy s hs =>
      (hdt 3 _ (hin y hy s (hIoo s hs))).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_snoc y s))
  -- the divergence theorem on the box, for the three space components at x₄ = s₀
  have hf'e : ∀ (i : Fin 3) (y : Fin 3 → ℝ),
      ((fderiv ℝ (t i.castSucc) (Fin.snoc y s₀ : Pt)).comp snocL) (Pi.single i 1)
        = pd (t i.castSucc) i.castSucc (Fin.snoc y s₀ : Pt) := fun i y => by
    rw [ContinuousLinearMap.comp_apply, snocL_apply, snoc_single]; rfl
  have hdivthm := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i y => t i.castSucc (Fin.snoc y s₀ : Pt))
    (fun i y => (fderiv ℝ (t i.castSucc) (Fin.snoc y s₀ : Pt)).comp snocL) ∅ Set.countable_empty
    (fun i => hslice _ (htc _) s₀ hs₀)
    (fun y hy i => (hdt _ _ (hin y ⟨fun k => (hy.1 k (Set.mem_univ k)).1.le,
      fun k => (hy.1 k (Set.mem_univ k)).2.le⟩ s₀ hs₀)).hasFDerivAt.comp y (hasFDerivAt_snoc s₀ y))
    (by
      simp only [hf'e]
      exact (continuousOn_finsetSum _ fun i _ => hslice _ (hpdc _ _) s₀ hs₀).integrableOn_compact
        isCompact_Icc)
  have hint : ∫ y in Set.Icc a b, pd (t 3) 3 (Fin.snoc y s₀ : Pt)
      = -∫ y in Set.Icc a b, ∑ i : Fin 3,
          ((fderiv ℝ (t i.castSucc) (Fin.snoc y s₀ : Pt)).comp snocL) (Pi.single i 1) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    simp only [hf'e]
    have h := hdiv y hy
    rw [Fin.sum_univ_castSucc, last3] at h
    linarith
  convert hL.2 using 1
  rw [hint, hdivthm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Box

theorem t49_C1 {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hU : IsOpen U)
    (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) (hdet : ∀ y ∈ U, (g y).det ≠ 0) (κ : ℝ) {x : Pt}
    (hx : x ∈ U) (α σ : Fin 4) : ContDiffAt ℝ 1 (t49 g κ α σ) x := by
  have hgu : ∀ μ ν, ContDiffAt ℝ 2 (fun z => gup (g z) μ ν) x := gup_C2 hU hC2 hdet hx
  have hgd : ∀ μ ν, ContDiffAt ℝ 1 (fun z => gdu g σ z μ ν) x := fun μ ν => contDiffAt_pd1 (hgu μ ν) σ
  have hG : ∀ μ ν τ, ContDiffAt ℝ 1 (fun z => Gam45 g μ ν τ z) x := fun μ ν τ =>
    (contDiffAt_chr23 (C2at' hU hC2 hx) (hdet x hx) μ ν τ).neg
  have hH : ContDiffAt ℝ 1 (H47a g) x := by
    show ContDiffAt ℝ 1 (fun y => ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g y) μ ν * Gam45 g μ β α y * Gam45 g ν α β y) x
    exact ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ => ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ =>
      (((hgu μ ν).of_le (by norm_num)).mul (hG μ β α)).mul (hG ν α β)
  show ContDiffAt ℝ 1 (fun y => -(1 / (2 * κ)) * (∑ μ, ∑ ν, gdu g σ y μ ν * Gam45 g μ ν α y
    - (if α = σ then 1 else 0) * H47a g y)) x
  exact contDiffAt_const.mul ((ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ => (hgd μ ν).mul (hG μ ν α)).sub
    (contDiffAt_const.mul hH))

theorem eq49aField : Eq49aField := by
  intro U g κ σ a b s₀ r hU hC2 hs hdet hκ hab hr hin hrow
  refine eq49a (fun α => t49 g κ α σ) U a b s₀ r hab hr hU
    (fun α x hx => (t49_C1 hU hC2 hdet κ hx α σ).contDiffWithinAt) hin fun y hy => ?_
  exact (eq49 U g hU hC2 hs hdet κ hκ _ (hin y hy s₀ ⟨by linarith, by linarith⟩)).2.2 (hrow y hy) σ


/-! ## Further lemmas -/

/-- Γ at a jet is linear in the g^{μν}_σ: Γ(G, D + εE) = Γ(G, D) + ε Γ(G, E). -/
theorem ΓJ_line_D (G : Matrix (Fin 4) (Fin 4) ℝ) (D E : Fin 4 → Fin 4 → Fin 4 → ℝ) (ε : ℝ) (μ ν σ : Fin 4) :
    ΓJ G (fun c a b => D c a b + ε * E c a b) μ ν σ = ΓJ G D μ ν σ + ε * ΓJ G E μ ν σ := by
  simp only [ΓJ, brJ, dlow, Fin.sum_univ_four]
  ring

/-! ### The symmetry of G in the first row of p. 804 -/

/-- A nonsymmetric g^{μν}: 1 on the diagonal and G₀₁ = 1 (Einstein's g^{12}), det G = 1. -/
noncomputable def Gtri : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The inverse of `Gtri`. -/
noncomputable def GtriInv : Matrix (Fin 4) (Fin 4) ℝ := !![1, -1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The direction E: E₀₀₁ = E₀₁₀ = 1 (Einstein's δg^{12}_1 = δg^{21}_1 = 1), every other entry 0. -/
def Etri : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c a b => if c = 0 ∧ (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) then 1 else 0

theorem Gtri_mul : GtriInv * Gtri = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Gtri, GtriInv, Matrix.mul_apply, Fin.sum_univ_four]

theorem Gtri_inv : Gtri⁻¹ = GtriInv := Matrix.inv_eq_left_inv Gtri_mul

theorem Gtri_det : Gtri.det ≠ 0 := by
  intro h
  have := congrArg Matrix.det Gtri_mul
  rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

theorem Etri_symm (c a b : Fin 4) : Etri c a b = Etri c b a := by
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [Etri]

/-- Γ(Gtri, E1) (E1: g^{11}_1 = 1 alone), every entry. -/
noncomputable def tabTD : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![-1/2, -1, 0, 0], ![1/2, 1/2, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![1/2, 1/2, 0, 0], ![-1/2, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

/-- Γ(Gtri, Etri), every entry. -/
noncomputable def tabTE : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![1, 1, 0, 0], ![-1, -1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![-1, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

theorem ΓJ_tri_E1 (μ ν σ : Fin 4) : ΓJ Gtri E1 μ ν σ = tabTD μ ν σ := by
  simp only [ΓJ, brJ, dlow, Gtri_inv]
  fin_cases μ <;> fin_cases ν <;> fin_cases σ <;> norm_num [GtriInv, Gtri, E1, tabTD, Fin.sum_univ_four]

theorem ΓJ_tri_Etri (μ ν σ : Fin 4) : ΓJ Gtri Etri μ ν σ = tabTE μ ν σ := by
  simp only [ΓJ, brJ, dlow, Gtri_inv]
  fin_cases μ <;> fin_cases ν <;> fin_cases σ <;> norm_num [GtriInv, Gtri, Etri, tabTE, Fin.sum_univ_four]

/-- H along the line: −¼ + ε/2. -/
theorem lagJ_tri_line (ε : ℝ) :
    LagJ (Gtri + ε • (0 : Matrix (Fin 4) (Fin 4) ℝ)) (fun c a b => E1 c a b + ε * Etri c a b)
      = -(1 / 4) + ε * (1 / 2) := by
  simp only [smul_zero, add_zero, LagJ, ΓJ_line_D, ΓJ_tri_E1, ΓJ_tri_Etri]
  simp [Fin.sum_univ_four, tabTD, tabTE, Gtri]
  ring

/-- An example for `EqDeltaH804`: with g^{μν} not symmetric (det G = 1) and D, H, E symmetric, the first row of p. 804
fails. Along the line H has the derivative ½, the first row's right side is 0. So the symmetry of G, the one hypothesis
`eqDeltaH804_general` keeps, cannot be dropped. -/
theorem deltaH804_needs_symm_G :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (H : Matrix (Fin 4) (Fin 4) ℝ)
      (E : Fin 4 → Fin 4 → Fin 4 → ℝ), G.det ≠ 0 ∧ ¬ (∀ μ ν, G μ ν = G ν μ) ∧ (∀ σ μ ν, D σ μ ν = D σ ν μ) ∧
      (∀ μ ν, H μ ν = H ν μ) ∧ (∀ σ μ ν, E σ μ ν = E σ ν μ) ∧
      HasDerivAt (fun ε : ℝ => LagJ (G + ε • H) (fun c a b => D c a b + ε * E c a b)) (1 / 2) 0 ∧
      ∑ μ, ∑ ν, ∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β * H μ ν
          + 2 * ∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν * ΓJ G D μ β α
              * deriv (fun ε : ℝ => ΓJ (G + ε • H) (fun c a b => D c a b + ε * E c a b) ν α β) 0 = 0 := by
  refine ⟨Gtri, E1, 0, Etri, Gtri_det, fun h => ?_, E1_symm, fun _ _ => rfl, Etri_symm, ?_, ?_⟩
  · have := h 0 1
    simp [Gtri] at this
  · have hf : (fun ε : ℝ => LagJ (Gtri + ε • (0 : Matrix (Fin 4) (Fin 4) ℝ))
        (fun c a b => E1 c a b + ε * Etri c a b)) = fun ε => -(1 / 4) + ε * (1 / 2) := funext lagJ_tri_line
    rw [hf]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (1 / 2 : ℝ)).const_add (-(1 / 4) : ℝ)
  · have hd : ∀ ν α β, deriv (fun ε : ℝ => ΓJ (Gtri + ε • (0 : Matrix (Fin 4) (Fin 4) ℝ))
        (fun c a b => E1 c a b + ε * Etri c a b) ν α β) 0 = tabTE ν α β := by
      intro ν α β
      simp only [smul_zero, add_zero, ΓJ_line_D]
      rw [(hasDerivAt_lD (ΓJ Gtri E1) (ΓJ Gtri Etri) ν α β).deriv, ΓJ_tri_Etri]
    simp only [hd, ΓJ_tri_E1, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    norm_num [Fin.sum_univ_four, tabTD, tabTE, Gtri]

/-! ### Symmetric directions in (48) -/

/-- D: g^{11}_2 = 1 alone (Lean D₁₀₀ = 1). -/
def Dw2 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c a b => if c = 1 ∧ a = 0 ∧ b = 0 then 1 else 0

/-- An antisymmetric direction: E₀₀₁ = 1, E₀₁₀ = −1 (Einstein's δg^{12}_1 = −δg^{21}_1 = 1). -/
def Ew2 : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun c a b => if c = 0 ∧ a = 0 ∧ b = 1 then 1 else if c = 0 ∧ a = 1 ∧ b = 0 then -1 else 0

theorem Dw2_symm (c a b : Fin 4) : Dw2 c a b = Dw2 c b a := by
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [Dw2]

theorem Ew2_anti (c a b : Fin 4) : Ew2 c a b = -Ew2 c b a := by
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [Ew2]

/-- Γ(1, Dw2), every entry. -/
noncomputable def tabWD : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, -1/2, 0, 0], ![1/2, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![1/2, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

/-- Γ(1, Ew2), every entry. -/
noncomputable def tabWE : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

theorem ΓJ_one_Dw2 (μ ν σ : Fin 4) : ΓJ 1 Dw2 μ ν σ = tabWD μ ν σ := by
  simp only [ΓJ, brJ, dlow, inv_one]
  fin_cases μ <;> fin_cases ν <;> fin_cases σ <;> norm_num [Matrix.one_apply, Dw2, tabWD, Fin.sum_univ_four]

theorem ΓJ_one_Ew2 (μ ν σ : Fin 4) : ΓJ 1 Ew2 μ ν σ = tabWE μ ν σ := by
  simp only [ΓJ, brJ, dlow, inv_one]
  fin_cases μ <;> fin_cases ν <;> fin_cases σ <;> norm_num [Matrix.one_apply, Ew2, tabWE, Fin.sum_univ_four]

/-- H along the line: −¼ + 2ε − 2ε². -/
theorem lagJ_w2_line (ε : ℝ) :
    LagJ ((1 : Matrix (Fin 4) (Fin 4) ℝ) + ε • (0 : Matrix (Fin 4) (Fin 4) ℝ)) (fun c a b => Dw2 c a b + ε * Ew2 c a b)
      = -(1 / 4) + 2 * ε - 2 * ε ^ 2 := by
  simp only [smul_zero, add_zero, LagJ, ΓJ_line_D, ΓJ_one_Dw2, ΓJ_one_Ew2]
  simp [Fin.sum_univ_four, tabWD, tabWE, Matrix.one_apply]
  ring

/-- An example for `Eq48`: the coefficients of (48) give the first variation only along symmetric directions. At g^{μν}
= δ_{μν} (symmetric, det 1) and D symmetric, along the line with H = 0 and E antisymmetric in its last two indices, H
has the derivative 2, while the coefficients' value is 0 (Γ symmetric in μ, ν against E antisymmetric). The restriction
of δ to symmetric jets in the header's reading is needed. -/
theorem eq48_needs_symm_directions :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (H : Matrix (Fin 4) (Fin 4) ℝ)
      (E : Fin 4 → Fin 4 → Fin 4 → ℝ), G.det ≠ 0 ∧ (∀ μ ν, G μ ν = G ν μ) ∧ (∀ σ μ ν, D σ μ ν = D σ ν μ) ∧
      (∀ μ ν, H μ ν = H ν μ) ∧ (∀ σ μ ν, E σ μ ν = -E σ ν μ) ∧
      HasDerivAt (fun ε : ℝ => LagJ (G + ε • H) (fun c a b => D c a b + ε * E c a b)) 2 0 ∧
      ∑ μ, ∑ ν, (-∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β) * H μ ν
          + ∑ σ, ∑ μ, ∑ ν, ΓJ G D μ ν σ * E σ μ ν = 0 := by
  refine ⟨1, Dw2, 0, Ew2, by simp, fun μ ν => ?_, Dw2_symm, fun _ _ => rfl, Ew2_anti, ?_, ?_⟩
  · rw [Matrix.one_apply, Matrix.one_apply]
    by_cases h : μ = ν
    · simp [h]
    · simp [h, Ne.symm h]
  · have hf : (fun ε : ℝ => LagJ ((1 : Matrix (Fin 4) (Fin 4) ℝ) + ε • (0 : Matrix (Fin 4) (Fin 4) ℝ))
        (fun c a b => Dw2 c a b + ε * Ew2 c a b)) = fun ε => -(1 / 4) + 2 * ε - 2 * ε ^ 2 := funext lagJ_w2_line
    rw [hf]
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (-(1 / 4) : ℝ)).fun_sub
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 : ℝ))
    simpa using this
  · simp only [ΓJ_one_Dw2, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    simp [Fin.sum_univ_four, tabWD, Ew2]

/-! ### Uniqueness in (48) and the annihilator of `EqConstrained`: symmetric coefficients -/

/-- The antisymmetric array with K₀₁ = 1, K₁₀ = −1. -/
def Kanti : Matrix (Fin 4) (Fin 4) ℝ := fun μ ν => if μ = 0 ∧ ν = 1 then 1 else if μ = 1 ∧ ν = 0 then -1 else 0

theorem sum_Kanti (h : Matrix (Fin 4) (Fin 4) ℝ) (hh : ∀ μ ν, h μ ν = h ν μ) :
    ∑ μ, ∑ ν, Kanti μ ν * h μ ν = 0 := by
  simp [Fin.sum_univ_four, Kanti, hh 1 0]

/-- For `Eq48`: uniqueness needs the coefficients symmetric. At every jet of `Eq48`, A + K and B + K' with K, K'
antisymmetric and not 0 are coefficients of the first variation along every line of symmetric jets, neither symmetric,
A + K ≠ A and B + K' ≠ B: an antisymmetric part pairs to 0 with a symmetric variation. -/
theorem eq48_needs_symm_coefficients (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hdet : G.det ≠ 0) (hG : ∀ μ ν, G μ ν = G ν μ) (hD : ∀ σ μ ν, D σ μ ν = D σ ν μ) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → Fin 4 → Fin 4 → ℝ),
      ¬ (∀ μ ν, A μ ν = A ν μ) ∧ ¬ (∀ σ μ ν, B σ μ ν = B σ ν μ) ∧
      A 0 1 ≠ -∑ α, ∑ β, ΓJ G D 0 β α * ΓJ G D 1 α β ∧ B 0 0 1 ≠ ΓJ G D 0 1 0 ∧
      ∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ μ ν, H μ ν = H ν μ) → (∀ σ μ ν, E σ μ ν = E σ ν μ) →
        HasDerivAt (fun ε : ℝ => LagJ (G + ε • H) (fun c a b => D c a b + ε * E c a b))
          (∑ μ, ∑ ν, A μ ν * H μ ν + ∑ σ, ∑ μ, ∑ ν, B σ μ ν * E σ μ ν) 0 := by
  set C : Matrix (Fin 4) (Fin 4) ℝ := fun μ ν => -∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β with hC
  have hCs : ∀ μ ν, C μ ν = C ν μ := fun μ ν => by
    simp only [hC]
    rw [Finset.sum_comm]
    arith_congr
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => mul_comm _ _
  refine ⟨C + Kanti, fun σ μ ν => ΓJ G D μ ν σ + (if σ = 0 then Kanti μ ν else 0), fun h => ?_, fun h => ?_,
    ?_, ?_, fun H E hH hE => ?_⟩
  · have := h 0 1
    rw [Matrix.add_apply, Matrix.add_apply, hCs 0 1] at this
    norm_num [Kanti] at this
  · have := h 0 0 1
    norm_num [Kanti, ΓJ_symm G D hD 0 1 0] at this
  · rw [Matrix.add_apply, hC]
    norm_num [Kanti]
  · simp [Kanti]
  · refine ((eq48 G D hdet hG hD).1 H E hH hE).congr_deriv ?_
    have hK : ∑ σ, ∑ μ, ∑ ν, (if σ = 0 then Kanti μ ν else 0) * E σ μ ν = 0 := by
      simp [Fin.sum_univ_four, Kanti, hE 0 0 1]
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, sum_Kanti H hH, add_zero, hK]
    rfl

/-- For `EqConstrained`: the annihilator clause needs E symmetric. At g_{μν} = (4) the antisymmetric K annihilates every
symmetric h (admissible or not), and is no multiple of the g_{μν}. -/
theorem eqConstrained_needs_symm_E :
    ∃ G E : Matrix (Fin 4) (Fin 4) ℝ, G.det ≠ 0 ∧ (∀ μ ν, G μ ν = G ν μ) ∧ (∀ μ ν, E μ ν = -E ν μ) ∧
      (∀ h : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, h μ ν = h ν μ) → ∑ μ, ∑ ν, G μ ν * h μ ν = 0 →
        ∑ μ, ∑ ν, E μ ν * h μ ν = 0) ∧ ¬ ∃ c : ℝ, ∀ μ ν, E μ ν = c * G μ ν := by
  refine ⟨etaM, Kanti, by rw [etaM_det]; norm_num, etaM_symm, fun μ ν => ?_, fun h hh _ => sum_Kanti h hh, ?_⟩
  · fin_cases μ <;> fin_cases ν <;> simp [Kanti]
  · rintro ⟨c, hc⟩
    have := hc 0 1
    simp [Kanti, etaM] at this

/-! ### `Eq49Unimodular` met by a change of coordinates that is not affine -/

open Einstein1915.Nov18 (eta4) in
/-- The covariant law (11) carries g3 J back to (4): cov2 J (g3 J) = η where det J ≠ 0. -/
theorem cov2_g3 {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : J.det ≠ 0) (σ τ : Fin 4) : cov2 J (g3 J) σ τ = eta4 σ τ := by
  have hm : (J⁻¹)ᵀ * g3 J * J⁻¹ = eta4 := by
    have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
    rw [g3_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv J hu,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv J hu, Matrix.mul_one]
  have he : cov2 J (g3 J) σ τ = ((J⁻¹)ᵀ * g3 J * J⁻¹) σ τ := by
    simp only [cov2, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [he, hm]

/-- For `Eq49Unimodular`: its hypotheses are met with a change of coordinates that is not affine (the Jacobian of `sqz`
varies) and a field that is not constant: g = `flatPull sqz` (B_{μν} = 0 everywhere), e = `sqz`, g′ = (4), U the whole
space, so g′ = (4) is the law (11) of g and √−g′ = 1; `eq49Unimodular` then gives (49) for g′ at every point (all its
hypotheses discharged here). -/
theorem eq49Unimodular_nonvacuous (κ : ℝ) (hκ : κ ≠ 0) :
    jac sqz 0 0 0 ≠ jac sqz (Pi.single 3 1) 0 0 ∧
    (∀ z, flatMetric (sqz z) = Matrix.of (cov2 (jac sqz z) (flatPull sqz z))) ∧
    (∀ y μ ν, B44 (flatPull sqz) y μ ν = 0) ∧ (∀ y, sqrtg flatMetric (sqz y) = 1) ∧
    ∀ y σ, ∑ α, pd (t49 flatMetric κ α σ) α (sqz y) = 0 := by
  have hlaw : ∀ z, flatMetric (sqz z) = Matrix.of (cov2 (jac sqz z) (flatPull sqz z)) := fun z => by
    ext σ τ
    rw [Matrix.of_apply, flatPull, cov2_g3 (by rw [jac_sqz_det]; norm_num)]
    rfl
  refine ⟨?_, hlaw, B44_sqz, fun y => sqrtg_flat _, fun y σ => ?_⟩
  · rw [jac_sqz, jac_sqz]
    simp only [jacS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one, Pi.zero_apply]
    simp
    intro h
    linarith [Real.add_one_le_exp (1 : ℝ)]
  · exact eq49Unimodular (flatPull sqz) flatMetric sqz Set.univ κ (sqz_smooth.of_le (by norm_num))
      (sqz_symm_smooth.of_le (by norm_num)) hlaw (fun μ ν => (sqzG_smooth μ ν).of_le (by norm_num)) sqzG_symm
      (fun z => by rw [sqzG_det]; norm_num) isOpen_univ (fun y _ => B44_sqz y) (fun y _ => sqrtg_flat _) hκ y
      (Set.mem_univ y) σ

end Einstein1916.Grundlage
