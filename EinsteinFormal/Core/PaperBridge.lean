import EinsteinFormal.Core.CoordinateGR
import EinsteinFormal.Nov1915.Defs
import EinsteinFormal.Grundlage1916.Defs28
import EinsteinFormal.Grundlage1916.Defs29
import EinsteinFormal.Grundlage1916.Proofs24

/-!
# Paper Bridge (`EinsteinFormal.Core.PaperBridge`)

Exact equivalence lemmas connecting the dimension-parametric reusable core (`EinsteinFormal.Core`) to the historical
definitions in the 1915 and 1916 papers (`Einstein1915.Nov4` and `Einstein1916.Grundlage`), without modifying any
frozen historical statement or definition:
* `Nov1915`: `pderiv = pd`, `pderiv2 = pd2`, `christoffel1 = br`, `christoffel2 = chr`.
* `Grundlage1916`: `minkowskiEinstein = flatMetric`, `christoffel2 = chr23` (for symmetric metrics),
  `-christoffel2 = Gam45`, `covDerivCovec = ext1`, `covDerivTensor2 = ext2`, `riemann = B43`, `ricci = B44`.
-/

namespace EinsteinFormal.Core

open Matrix Finset

/-! ## Bridge to 4 November 1915 (`Einstein1915.Nov4`) -/

theorem pderiv_eq_nov4 (f : Point 4 → ℝ) (c : Fin 4) (x : Point 4) :
    pderiv f c x = Einstein1915.Nov4.pd f c x := rfl

theorem pderiv2_eq_nov4 (f : Point 4 → ℝ) (a b : Fin 4) (x : Point 4) :
    pderiv2 f a b x = Einstein1915.Nov4.pd2 f a b x := rfl

theorem christoffel1_eq_nov4 (g : MetricField 4) (μ ν α : Fin 4) (x : Point 4) :
    christoffel1 g μ ν α x = Einstein1915.Nov4.br g μ ν α x := rfl

theorem christoffel2_eq_nov4 (g : MetricField 4) (μ ν σ : Fin 4) (x : Point 4) :
    christoffel2 g μ ν σ x = Einstein1915.Nov4.chr g μ ν σ x := rfl

/-! ## Bridge to *Die Grundlage der allgemeinen Relativitätstheorie* (1916) -/

theorem minkowskiEinstein_eq_flatMetric :
    minkowskiEinstein = Einstein1916.Grundlage.flatMetric := rfl

theorem invMetric_eq_gup_of_symm {g : MetricField 4} {x : Point 4}
    (hsym : ∀ a b, g x a b = g x b a) (τ α : Fin 4) :
    invMetric g x τ α = Einstein1916.Grundlage.gup (g x) τ α := by
  rw [Einstein1916.Grundlage.gup_apply]
  unfold invMetric
  have htr : (g x)ᵀ = g x := by ext a b; exact hsym b a
  have hinv_tr : ((g x)⁻¹)ᵀ = (g x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, htr]
  exact congr_fun (congr_fun hinv_tr α) τ

theorem christoffel2_eq_chr23 {g : MetricField 4} {x : Point 4}
    (hsym : ∀ a b, g x a b = g x b a) (μ ν τ : Fin 4) :
    christoffel2 g μ ν τ x = Einstein1916.Grundlage.chr23 g μ ν τ x := by
  unfold christoffel2 Einstein1916.Grundlage.chr23
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [invMetric_eq_gup_of_symm hsym τ α, christoffel1_eq_nov4]

theorem neg_christoffel2_eq_Gam45 {g : MetricField 4} {x : Point 4}
    (hsym : ∀ a b, g x a b = g x b a) (μ ν τ : Fin 4) :
    -christoffel2 g μ ν τ x = Einstein1916.Grundlage.Gam45 g μ ν τ x := by
  rw [christoffel2_eq_chr23 hsym]; rfl

theorem covDerivCovec_eq_ext1 {g : MetricField 4} {x : Point 4}
    (hsym : ∀ a b, g x a b = g x b a) (A : Point 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    covDerivCovec g A x μ ν = Einstein1916.Grundlage.ext1 g A x μ ν := by
  unfold covDerivCovec Einstein1916.Grundlage.ext1
  simp only [Matrix.of_apply, pderiv_eq_nov4]
  refine congrArg₂ (· - ·) rfl ?_
  refine Finset.sum_congr rfl fun τ _ => by rw [christoffel2_eq_chr23 hsym]

theorem covDerivTensor2_eq_ext2 {g : MetricField 4} {x : Point 4}
    (hsym : ∀ a b, g x a b = g x b a) (A : Point 4 → Matrix (Fin 4) (Fin 4) ℝ) (μ ν σ : Fin 4) :
    covDerivTensor2 g A x μ ν σ = Einstein1916.Grundlage.ext2 g A x μ ν σ := by
  unfold covDerivTensor2 Einstein1916.Grundlage.ext2
  rw [pderiv_eq_nov4]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_
  · refine Finset.sum_congr rfl fun τ _ => by rw [christoffel2_eq_chr23 hsym]
  · refine Finset.sum_congr rfl fun τ _ => by rw [christoffel2_eq_chr23 hsym]

theorem riemann_eq_B43 {g : MetricField 4} {x : Point 4}
    (hsym : ∀ᶠ z in nhds x, ∀ a b, g z a b = g z b a) (ρ μ σ τ : Fin 4) :
    riemann g x ρ μ σ τ = Einstein1916.Grundlage.B43 g x ρ μ σ τ := by
  have hchr_ev : ∀ a b c : Fin 4,
      christoffel2 g a b c =ᶠ[nhds x] Einstein1916.Grundlage.chr23 g a b c := by
    intro a b c
    filter_upwards [hsym] with z hz
    exact christoffel2_eq_chr23 hz a b c
  have hchr_x : ∀ a b c : Fin 4,
      christoffel2 g a b c x = Einstein1916.Grundlage.chr23 g a b c x :=
    fun a b c => (hchr_ev a b c).self_of_nhds
  unfold riemann Einstein1916.Grundlage.B43
  rw [pderiv_congr_nhds (hchr_ev μ σ ρ), pderiv_congr_nhds (hchr_ev μ τ ρ),
      pderiv_eq_nov4, pderiv_eq_nov4]
  have hs1 : ∑ α : Fin 4, christoffel2 g μ τ α x * christoffel2 g α σ ρ x
      = ∑ α : Fin 4, Einstein1916.Grundlage.chr23 g μ τ α x * Einstein1916.Grundlage.chr23 g α σ ρ x :=
    Finset.sum_congr rfl fun α _ => by rw [hchr_x, hchr_x]
  have hs2 : ∑ α : Fin 4, christoffel2 g μ σ α x * christoffel2 g α τ ρ x
      = ∑ α : Fin 4, Einstein1916.Grundlage.chr23 g μ σ α x * Einstein1916.Grundlage.chr23 g α τ ρ x :=
    Finset.sum_congr rfl fun α _ => by rw [hchr_x, hchr_x]
  rw [hs1, hs2]
  ring

theorem ricci_eq_B44 {g : MetricField 4} {x : Point 4}
    (hsym : ∀ᶠ z in nhds x, ∀ a b, g z a b = g z b a) (μ ν : Fin 4) :
    ricci g x μ ν = Einstein1916.Grundlage.B44 g x μ ν := by
  unfold ricci Einstein1916.Grundlage.B44
  refine Finset.sum_congr rfl fun ρ _ => riemann_eq_B43 hsym ρ μ ν ρ

end EinsteinFormal.Core
