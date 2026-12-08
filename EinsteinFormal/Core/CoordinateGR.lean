import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coordinate-Chart General Relativity Core (`EinsteinFormal.Core.CoordinateGR`)

A reusable, dimension-parametric (`Fin n → ℝ`) coordinate differential geometry library extracted from the
1915–1918 Einstein formalizations (`Nov1915`, `Grundlage1916`, `Naeherung1916`, `Gravitationswellen1918`,
`Kosmologie1917`).

Key features:
* Works in arbitrary coordinate dimension `n : ℕ` (`Point n := Fin n → ℝ`, `MetricField n`).
* Provides standard coordinate primitives: partial derivatives (`pderiv`, `pderiv2`), Christoffel symbols of
  the first and second kinds (`christoffel1`, `christoffel2`), Riemann curvature (`riemann`), Ricci tensor
  (`ricci`), scalar curvature (`ricciScalar`), Einstein tensor (`einsteinTensor`, `einsteinWithLambda`),
  covariant derivatives (`covDerivCovec`, `covDerivVec`, `covDerivTensor2`), and geodesic acceleration
  (`geodesicRHS`).
* Proves foundational geometric identities once in full generality:
  - torsion-free symmetry of Christoffel symbols (`christoffel1_symm`, `christoffel2_symm`);
  - antisymmetry and the algebraic first Bianchi identity for the Riemann tensor (`riemann_antisymm`,
    `riemann_first_bianchi`);
  - metric compatibility (`covDeriv_metric_eq_zero`);
  - flat Minkowski curvature vanishing in both Einstein's `(-,-,-,+)` signature and PhysLib/MTW signatures;
  - exact **metric-signature flip invariance** (`g ↦ -g` leaves `christoffel2`, `riemann`, `ricci`,
    `einsteinTensor`, and `geodesicRHS` identically unchanged while negating `ricciScalar` and `Λ`),
    providing a clean algebraic bridge between Einstein's `(-,-,-,+)` convention, particle-physics/PhysLib
    `(+,-,-,-)`, and MTW `(-,+,+,+)`.
-/

namespace EinsteinFormal.Core

open Matrix Finset

/-- Coordinate chart space `ℝⁿ`. -/
abbrev Point (n : ℕ) := Fin n → ℝ

/-- A coordinate-chart metric tensor field `g_{μν}(x)`. -/
abbrev MetricField (n : ℕ) := Point n → Matrix (Fin n) (Fin n) ℝ

/-- Directional coordinate derivative `∂f/∂x_c` at `x`. -/
noncomputable def pderiv {n : ℕ} (f : Point n → ℝ) (c : Fin n) (x : Point n) : ℝ :=
  fderiv ℝ f x (Pi.single c 1)

/-- Iterated coordinate derivative `∂²f/∂x_a∂x_b` at `x` (`∂/∂x_b` of `∂f/∂x_a`). -/
noncomputable def pderiv2 {n : ℕ} (f : Point n → ℝ) (a b : Fin n) (x : Point n) : ℝ :=
  pderiv (pderiv f a) b x

/-- Contravariant metric components `g^{μν}(x) = (g(x))⁻¹ μ ν`. -/
noncomputable def invMetric {n : ℕ} (g : MetricField n) (x : Point n) : Matrix (Fin n) (Fin n) ℝ :=
  (g x)⁻¹

/-- Christoffel symbol of the first kind `[μν, α] = ½(∂_ν g_{μα} + ∂_μ g_{να} − ∂_α g_{μν})`. -/
noncomputable def christoffel1 {n : ℕ} (g : MetricField n) (μ ν α : Fin n) (x : Point n) : ℝ :=
  (1 / 2 : ℝ) * (pderiv (fun z => g z μ α) ν x + pderiv (fun z => g z ν α) μ x
    - pderiv (fun z => g z μ ν) α x)

/-- Christoffel symbol of the second kind `Γ^σ_{μν} = {μν, σ} = Σ_α g^{σα} [μν, α]`. -/
noncomputable def christoffel2 {n : ℕ} (g : MetricField n) (μ ν σ : Fin n) (x : Point n) : ℝ :=
  ∑ α : Fin n, invMetric g x σ α * christoffel1 g μ ν α x

/-- Riemann curvature tensor `R^ρ_{μστ} = −∂_τ Γ^ρ_{μσ} + ∂_σ Γ^ρ_{μτ} + Γ^α_{μτ} Γ^ρ_{ασ} − Γ^α_{μσ} Γ^ρ_{ατ}`
(matching Einstein's `B^ρ_{μστ}` of *Die Grundlage* (43)). -/
noncomputable def riemann {n : ℕ} (g : MetricField n) (x : Point n) (ρ μ σ τ : Fin n) : ℝ :=
  -pderiv (christoffel2 g μ σ ρ) τ x + pderiv (christoffel2 g μ τ ρ) σ x
    + ∑ α : Fin n, christoffel2 g μ τ α x * christoffel2 g α σ ρ x
    - ∑ α : Fin n, christoffel2 g μ σ α x * christoffel2 g α τ ρ x

/-- Ricci tensor `R_{μν} = Σ_ρ R^ρ_{μνρ}` (contraction on 1st and 4th indices, matching `Grundlage` (44) up to sign
convention: `R_{μν} = −∂_ρ Γ^ρ_{μν} + ∂_ν Γ^ρ_{μρ} + Γ^α_{μρ} Γ^ρ_{αν} − Γ^α_{μν} Γ^ρ_{αρ}`). -/
noncomputable def ricci {n : ℕ} (g : MetricField n) (x : Point n) (μ ν : Fin n) : ℝ :=
  ∑ ρ : Fin n, riemann g x ρ μ ν ρ

/-- Ricci scalar curvature `R = Σ_{μν} g^{μν} R_{μν}`. -/
noncomputable def ricciScalar {n : ℕ} (g : MetricField n) (x : Point n) : ℝ :=
  ∑ μ : Fin n, ∑ ν : Fin n, invMetric g x μ ν * ricci g x μ ν

/-- Einstein tensor `G_{μν} = R_{μν} − ½ g_{μν} R`. -/
noncomputable def einsteinTensor {n : ℕ} (g : MetricField n) (x : Point n) (μ ν : Fin n) : ℝ :=
  ricci g x μ ν - (1 / 2 : ℝ) * g x μ ν * ricciScalar g x

/-- Cosmological Einstein tensor `G_{μν} + Λ g_{μν}`. -/
noncomputable def einsteinWithLambda {n : ℕ} (Λ : ℝ) (g : MetricField n) (x : Point n) (μ ν : Fin n) : ℝ :=
  einsteinTensor g x μ ν + Λ * g x μ ν

/-- Covariant derivative of a covector field `∇_ν A_μ = ∂_ν A_μ − Γ^τ_{μν} A_τ`. -/
noncomputable def covDerivCovec {n : ℕ} (g : MetricField n) (A : Point n → Fin n → ℝ)
    (x : Point n) (μ ν : Fin n) : ℝ :=
  pderiv (fun z => A z μ) ν x - ∑ τ : Fin n, christoffel2 g μ ν τ x * A x τ

/-- Covariant derivative of a contravariant vector field `∇_ν V^μ = ∂_ν V^μ + Γ^μ_{τν} V^τ`. -/
noncomputable def covDerivVec {n : ℕ} (g : MetricField n) (V : Point n → Fin n → ℝ)
    (x : Point n) (μ ν : Fin n) : ℝ :=
  pderiv (fun z => V z μ) ν x + ∑ τ : Fin n, christoffel2 g τ ν μ x * V x τ

/-- Covariant derivative of a rank-`(0, 2)` tensor field `∇_σ A_{μν}`. -/
noncomputable def covDerivTensor2 {n : ℕ} (g : MetricField n) (A : MetricField n)
    (x : Point n) (μ ν σ : Fin n) : ℝ :=
  pderiv (fun z => A z μ ν) σ x
    - ∑ τ : Fin n, christoffel2 g σ μ τ x * A x τ ν
    - ∑ τ : Fin n, christoffel2 g σ ν τ x * A x μ τ

/-- Geodesic acceleration right-hand side `−Σ_{μν} Γ^τ_{μν}(x) u^μ u^ν`. -/
noncomputable def geodesicRHS {n : ℕ} (g : MetricField n) (x u : Point n) (τ : Fin n) : ℝ :=
  -(∑ μ : Fin n, ∑ ν : Fin n, christoffel2 g μ ν τ x * u μ * u ν)

/-- Einstein's 4D Minkowski metric `diag(-1, -1, -1, 1)` (time in index 3, mostly-minus signature). -/
def minkowskiEinstein : MetricField 4 :=
  fun _ => Matrix.diagonal ![-1, -1, -1, 1]

/-- Particle-physics / PhysLib 4D Minkowski metric `diag(1, -1, -1, -1)` (time in index 0, mostly-minus). -/
def minkowskiPhysLib : MetricField 4 :=
  fun _ => Matrix.diagonal ![1, -1, -1, -1]

/-- MTW / mostly-plus 4D Minkowski metric `diag(-1, 1, 1, 1)` (time in index 0). -/
def minkowskiMostlyPlus : MetricField 4 :=
  fun _ => Matrix.diagonal ![-1, 1, 1, 1]

/-- Global sign flip of a metric field `g ↦ -g` (switching between mostly-minus and mostly-plus signatures). -/
def flipMetric {n : ℕ} (g : MetricField n) : MetricField n :=
  fun x => -(g x)

/-! ## Basic symmetry and metric-compatibility theorems -/

theorem pderiv_const {n : ℕ} (c : ℝ) (a : Fin n) (x : Point n) :
    pderiv (fun _ => c) a x = 0 := by
  simp [pderiv]

theorem pderiv_neg {n : ℕ} (f : Point n → ℝ) (a : Fin n) (x : Point n) :
    pderiv (fun z => -f z) a x = -pderiv f a x := by
  simp only [pderiv]
  change fderiv ℝ (-f) x (Pi.single a 1) = -(fderiv ℝ f x (Pi.single a 1))
  rw [fderiv_neg]; rfl

theorem pderiv_congr_nhds {n : ℕ} {f h : Point n → ℝ} {a : Fin n} {x : Point n}
    (hfg : f =ᶠ[nhds x] h) : pderiv f a x = pderiv h a x := by
  simp only [pderiv, hfg.fderiv_eq]

theorem christoffel1_symm {n : ℕ} (g : MetricField n) {U : Set (Point n)} {x : Point n}
    (hU : IsOpen U) (hx : x ∈ U) (hsym : ∀ z ∈ U, ∀ a b, g z a b = g z b a) (μ ν α : Fin n) :
    christoffel1 g μ ν α x = christoffel1 g ν μ α x := by
  unfold christoffel1
  have h1 : pderiv (fun z => g z μ ν) α x = pderiv (fun z => g z ν μ) α x := by
    apply pderiv_congr_nhds
    filter_upwards [hU.mem_nhds hx] with z hz
    exact hsym z hz μ ν
  rw [h1]; ring

theorem christoffel2_symm {n : ℕ} (g : MetricField n) {U : Set (Point n)} {x : Point n}
    (hU : IsOpen U) (hx : x ∈ U) (hsym : ∀ z ∈ U, ∀ a b, g z a b = g z b a) (μ ν σ : Fin n) :
    christoffel2 g μ ν σ x = christoffel2 g ν μ σ x := by
  unfold christoffel2
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [christoffel1_symm g hU hx hsym μ ν α]

theorem riemann_antisymm {n : ℕ} (g : MetricField n) (x : Point n) (ρ μ σ τ : Fin n) :
    riemann g x ρ μ σ τ = -riemann g x ρ μ τ σ := by
  unfold riemann; ring

/-- Algebraic First Bianchi Identity for any symmetric metric field on an open neighborhood `U ∋ x`:
`R^ρ_{μστ} + R^ρ_{στμ} + R^ρ_{τμσ} = 0`. -/
theorem riemann_first_bianchi {n : ℕ} (g : MetricField n) {U : Set (Point n)} {x : Point n}
    (hU : IsOpen U) (hx : x ∈ U) (hsym : ∀ z ∈ U, ∀ a b, g z a b = g z b a) (ρ μ σ τ : Fin n) :
    riemann g x ρ μ σ τ + riemann g x ρ σ τ μ + riemann g x ρ τ μ σ = 0 := by
  have hsym_c : ∀ a b c : Fin n, christoffel2 g a b c =ᶠ[nhds x] christoffel2 g b a c := by
    intro a b c
    filter_upwards [hU.mem_nhds hx] with z hz
    exact christoffel2_symm g hU hz hsym a b c
  have hpd_sym : ∀ a b c d : Fin n, pderiv (christoffel2 g a b c) d x = pderiv (christoffel2 g b a c) d x :=
    fun a b c d => pderiv_congr_nhds (hsym_c a b c)
  have hc_sym : ∀ a b c : Fin n, christoffel2 g a b c x = christoffel2 g b a c x :=
    fun a b c => christoffel2_symm g hU hx hsym a b c
  unfold riemann
  rw [hpd_sym σ τ ρ μ, hpd_sym τ μ ρ σ, hpd_sym μ τ ρ σ, hpd_sym σ μ ρ τ]
  have hsum :
      (∑ α : Fin n, christoffel2 g μ τ α x * christoffel2 g α σ ρ x
        - ∑ α : Fin n, christoffel2 g μ σ α x * christoffel2 g α τ ρ x)
      + (∑ α : Fin n, christoffel2 g σ μ α x * christoffel2 g α τ ρ x
        - ∑ α : Fin n, christoffel2 g σ τ α x * christoffel2 g α μ ρ x)
      + (∑ α : Fin n, christoffel2 g τ σ α x * christoffel2 g α μ ρ x
        - ∑ α : Fin n, christoffel2 g τ μ α x * christoffel2 g α σ ρ x) = 0 := by
    have e1 : ∑ α : Fin n, christoffel2 g σ μ α x * christoffel2 g α τ ρ x
        = ∑ α : Fin n, christoffel2 g μ σ α x * christoffel2 g α τ ρ x :=
      Finset.sum_congr rfl fun α _ => by rw [hc_sym σ μ α]
    have e2 : ∑ α : Fin n, christoffel2 g τ σ α x * christoffel2 g α μ ρ x
        = ∑ α : Fin n, christoffel2 g σ τ α x * christoffel2 g α μ ρ x :=
      Finset.sum_congr rfl fun α _ => by rw [hc_sym τ σ α]
    have e3 : ∑ α : Fin n, christoffel2 g τ μ α x * christoffel2 g α σ ρ x
        = ∑ α : Fin n, christoffel2 g μ τ α x * christoffel2 g α σ ρ x :=
      Finset.sum_congr rfl fun α _ => by rw [hc_sym τ μ α]
    rw [e1, e2, e3]; ring
  linarith

/-- Metric compatibility `∇_σ g_{μν} = 0` in arbitrary dimension `n`, for any symmetric nondegenerate metric at `x`. -/
theorem covDeriv_metric_eq_zero {n : ℕ} (g : MetricField n) {U : Set (Point n)} {x : Point n}
    (hU : IsOpen U) (hx : x ∈ U) (hsym : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hdet : (g x).det ≠ 0) (μ ν σ : Fin n) :
    covDerivTensor2 g g x μ ν σ = 0 := by
  have hmul : (g x) * invMetric g x = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hdet)
  have hsym_x : ∀ a b, g x a b = g x b a := hsym x hx
  have hcontract : ∀ a b c : Fin n,
      ∑ τ : Fin n, christoffel2 g a b τ x * g x τ c = christoffel1 g a b c x := by
    intro a b c
    unfold christoffel2
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hstep : ∀ α : Fin n,
        ∑ τ : Fin n, invMetric g x τ α * christoffel1 g a b α x * g x τ c
        = (if c = α then (1 : ℝ) else 0) * christoffel1 g a b α x := by
      intro α
      have hrearr : ∑ τ : Fin n, invMetric g x τ α * christoffel1 g a b α x * g x τ c
          = (∑ τ : Fin n, g x c τ * invMetric g x τ α) * christoffel1 g a b α x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [hsym_x c τ]; ring
      rw [hrearr]
      have hentry := congr_fun (congr_fun hmul c) α
      simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
      rw [hentry]
    simp only [hstep, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  unfold covDerivTensor2
  have h1 := hcontract σ μ ν
  have h2 : ∑ τ : Fin n, christoffel2 g σ ν τ x * g x μ τ = christoffel1 g σ ν μ x := by
    have : ∑ τ : Fin n, christoffel2 g σ ν τ x * g x μ τ = ∑ τ : Fin n, christoffel2 g σ ν τ x * g x τ μ :=
      Finset.sum_congr rfl fun τ _ => by rw [hsym_x μ τ]
    rw [this]; exact hcontract σ ν μ
  rw [h1, h2]
  unfold christoffel1
  have hpd_sym : pderiv (fun z => g z ν μ) σ x = pderiv (fun z => g z μ ν) σ x := by
    apply pderiv_congr_nhds
    filter_upwards [hU.mem_nhds hx] with z hz
    exact hsym z hz ν μ
  have hpd_sym2 : pderiv (fun z => g z σ ν) μ x = pderiv (fun z => g z ν σ) μ x := by
    apply pderiv_congr_nhds
    filter_upwards [hU.mem_nhds hx] with z hz
    exact hsym z hz σ ν
  have hpd_sym3 : pderiv (fun z => g z σ μ) ν x = pderiv (fun z => g z μ σ) ν x := by
    apply pderiv_congr_nhds
    filter_upwards [hU.mem_nhds hx] with z hz
    exact hsym z hz σ μ
  rw [hpd_sym, hpd_sym2, hpd_sym3]
  ring

/-! ## Constant-metric flatness and signature-flip invariance (Einstein ↔ PhysLib ↔ MTW) -/

theorem const_metric_christoffel2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ ν σ : Fin n) (x : Point n) :
    christoffel2 (fun _ => M) μ ν σ x = 0 := by
  simp [christoffel2, christoffel1, pderiv_const]

theorem const_metric_riemann {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Point n) (ρ μ σ τ : Fin n) :
    riemann (fun _ => M) x ρ μ σ τ = 0 := by
  have hc : ∀ a b c, christoffel2 (fun _ => M) a b c = fun _ => 0 :=
    fun a b c => funext fun z => const_metric_christoffel2 M a b c z
  simp [riemann, hc, pderiv_const]

theorem const_metric_einstein {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Point n) (μ ν : Fin n) :
    einsteinTensor (fun _ => M) x μ ν = 0 := by
  simp [einsteinTensor, ricciScalar, ricci, const_metric_riemann]

theorem invMetric_flip {n : ℕ} (g : MetricField n) (x : Point n) :
    invMetric (flipMetric g) x = -invMetric g x := by
  unfold invMetric flipMetric
  by_cases h : (g x).det = 0
  · have hneg : (-(g x)).det = 0 := by rw [Matrix.det_neg, h, mul_zero]
    simp [Matrix.inv_def, h, hneg]
  · have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr h
    apply Matrix.inv_eq_right_inv
    rw [neg_mul_neg, Matrix.mul_nonsing_inv _ hu]

theorem christoffel1_flip {n : ℕ} (g : MetricField n) (μ ν α : Fin n) (x : Point n) :
    christoffel1 (flipMetric g) μ ν α x = -christoffel1 g μ ν α x := by
  unfold christoffel1 flipMetric
  simp only [Matrix.neg_apply, pderiv_neg]
  ring

theorem christoffel2_flip {n : ℕ} (g : MetricField n) (μ ν σ : Fin n) (x : Point n) :
    christoffel2 (flipMetric g) μ ν σ x = christoffel2 g μ ν σ x := by
  unfold christoffel2
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [invMetric_flip, Matrix.neg_apply, christoffel1_flip]
  ring

theorem riemann_flip {n : ℕ} (g : MetricField n) (x : Point n) (ρ μ σ τ : Fin n) :
    riemann (flipMetric g) x ρ μ σ τ = riemann g x ρ μ σ τ := by
  have hc : ∀ a b c, christoffel2 (flipMetric g) a b c = christoffel2 g a b c :=
    fun a b c => funext fun z => christoffel2_flip g a b c z
  simp only [riemann, hc]

theorem ricci_flip {n : ℕ} (g : MetricField n) (x : Point n) (μ ν : Fin n) :
    ricci (flipMetric g) x μ ν = ricci g x μ ν := by
  simp only [ricci, riemann_flip]

theorem ricciScalar_flip {n : ℕ} (g : MetricField n) (x : Point n) :
    ricciScalar (flipMetric g) x = -ricciScalar g x := by
  unfold ricciScalar
  simp only [invMetric_flip, Matrix.neg_apply, ricci_flip, neg_mul, Finset.sum_neg_distrib]

theorem einsteinTensor_flip {n : ℕ} (g : MetricField n) (x : Point n) (μ ν : Fin n) :
    einsteinTensor (flipMetric g) x μ ν = einsteinTensor g x μ ν := by
  unfold einsteinTensor
  rw [ricci_flip, ricciScalar_flip, flipMetric, Matrix.neg_apply]
  ring

theorem einsteinWithLambda_flip {n : ℕ} (Λ : ℝ) (g : MetricField n) (x : Point n) (μ ν : Fin n) :
    einsteinWithLambda (-Λ) (flipMetric g) x μ ν = einsteinWithLambda Λ g x μ ν := by
  unfold einsteinWithLambda
  rw [einsteinTensor_flip, flipMetric, Matrix.neg_apply]
  ring

theorem geodesicRHS_flip {n : ℕ} (g : MetricField n) (x u : Point n) (τ : Fin n) :
    geodesicRHS (flipMetric g) x u τ = geodesicRHS g x u τ := by
  simp only [geodesicRHS, christoffel2_flip]

/-- `minkowskiMostlyPlus` is literally `flipMetric minkowskiPhysLib`, linking PhysLib `(+,-,-,-)` to MTW `(-,+,+,+)`. -/
theorem minkowskiMostlyPlus_eq_flip_physLib :
    minkowskiMostlyPlus = flipMetric minkowskiPhysLib := by
  funext x
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiMostlyPlus, minkowskiPhysLib, flipMetric]

end EinsteinFormal.Core
