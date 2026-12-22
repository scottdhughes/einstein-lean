import EinsteinFormal.FLRWSingularity.Proofs79

/-!
# The hypotheses of leg 79 are needed, and its conclusion applies to radiation and dust
-/

namespace EinsteinFormal.FLRWSingularity

open EinsteinFormal.Core Einstein1935.FLRW Set Filter Topology
open Einstein1916.Schwarzschild (kretschmann)

/-- `InitialSingularity` without `0 < ρ t₀` is false (Milne). -/
theorem drop_density : ¬ ∀ (κ k : ℝ) (a ρ p : ℝ → ℝ) (tb t₀ : ℝ), 0 < κ → ExpandingUniverse κ k a ρ p tb t₀ →
    Tendsto a (𝓝[>] tb) (𝓝 0) → ∀ x₀ : Point 4, rwLorentzianChart k a x₀ → x₀ 3 = t₀ →
      PastCurve k a tb t₀ 1 (comoving x₀) (t₀ - tb) ∧
      Tendsto (fun s => kretschmann (gRW k a) (comoving x₀ s)) (𝓝[<] (t₀ - tb)) atTop := by
  intro H
  obtain ⟨h1, h2, h3⟩ := milneControl 1 1 one_pos one_pos
  have hx : rwLorentzianChart (-1) id ![1, Real.pi / 2, 0, 1] := by
    refine ⟨by simp, by simp, by simp, by simp⟩
  obtain ⟨hc, hK⟩ := H 1 (-1) id _ _ 0 1 one_pos h1 h2 _ hx (by simp)
  have hev : ∀ᶠ s in 𝓝[<] ((1:ℝ) - 0), s ∈ Ico (0:ℝ) (1 - 0) := Ico_mem_nhdsLT (by norm_num)
  obtain ⟨s, hs, h⟩ := (hev.and (hK.eventually_ge_atTop 1)).exists
  rw [(h3 _ (hc.chart s hs)).2] at h
  exact absurd h (by norm_num)
/-- `FiniteAge` without `ρ + 3p ≥ 0` is false (de Sitter). -/
theorem drop_energy : ¬ ∀ (κ : ℝ) (a ρ p : ℝ → ℝ) (tb t₀ : ℝ), 0 < κ → tb < t₀ →
    (∀ t, ContDiffAt ℝ 2 a t ∧ 0 < a t) → 0 < deriv a t₀ →
    (∀ x : Point 4, rwLorentzianChart 0 a x → x 3 ∈ Ioc tb t₀ → rwFieldEq κ 0 0 a ρ p x) →
    t₀ - tb ≤ a t₀ / deriv a t₀ := by
  intro H
  obtain ⟨h1, h2, h3, h4⟩ := deSitterControl 1 0 2 one_pos two_pos
  exact h4 (by norm_num) (H 1 _ _ _ 0 2 one_pos two_pos h1 h2 h3)
/-- `InitialSingularity` applies in full to flat, closed and open radiation and to dust. -/
example (x₀ : Point 4) (k : ℝ) (hk : k * (1/2) < 1)
    (hx : rwLorentzianChart k (fun t => Real.sqrt (2 * t - k * t ^ 2)) x₀) (ht : x₀ 3 = 1/2) :
    Tendsto (fun s => kretschmann (gRW k fun t => Real.sqrt (2 * t - k * t ^ 2)) (comoving x₀ s)) (𝓝[<] (1/2 - 0)) atTop := by
  obtain ⟨h, hρ, ha⟩ := radiationUniverse 1 k (1/2) one_pos (by norm_num) hk
  exact (initialSingularity _ _ _ _ _ _ _ one_pos h hρ ha x₀ hx ht).2.2.2.2.2
example (x₀ : Point 4) (hx : rwLorentzianChart 0 (fun t => t ^ ((2:ℝ)/3)) x₀) (ht : x₀ 3 = 1) :
    Tendsto (fun s => kretschmann (gRW 0 fun t => t ^ ((2:ℝ)/3)) (comoving x₀ s)) (𝓝[<] (1 - 0)) atTop := by
  obtain ⟨h, hρ, ha⟩ := dustUniverse 1 1 one_pos one_pos
  exact (initialSingularity _ _ _ _ _ _ _ one_pos h hρ ha x₀ hx ht).2.2.2.2.2

end EinsteinFormal.FLRWSingularity
