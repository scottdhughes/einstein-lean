import EinsteinFormal.Energiesatz1918.Defs52

/-!
# Definitions: *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), §§ 2–3, leg 53

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 448–459. §§ 2–3, pp. 450–455,
as printed. Leg 52's layer (`t1`, `t2`, `Tfr`, `U16`, `gPol`, `gNach`, `uRest`, `pt3`, `JN`, `sq4`) is reused.

* `Ucx κ lam g T` is (16) with the matter density 𝔗^ν_σ any array of functions `T ν σ` (in a general chart matter is
  not at rest); `U16` is the case `T = Tfr g u ρ₀`.
* `Jsig U Ω σ t` is J_σ of p. 450 at the time t, the integral of 𝔘⁴_σ over the spatial region Ω; `SpDiv` is the
  integrand of the »Randbedingung« of p. 453.
* `IntLaw U Ω I σ` bundles the hypotheses of the integral law: (1) at every point of Ω × I (`Law1`), the
  »Randbedingung« at every time of I with its integrand integrable (`Rand`), and the integrability and domination that
  differentiation under the integral needs (`RegJ`). The same predicate is the hypothesis of the invariance theorem and
  what the two charts of the closed world are shown to satisfy.
* `boxPol` is the open coordinate region of (8). `affE ε b`, `affI ε b` are x′ = εx + b and its inverse for ε = ±1;
  `gTr ε b g`, `TTr ε b T`, `uTr ε u` are the field, the matter and the velocity in the new chart; (10) is
  (`eps10`, `b10`), (10a) is (`eps10a`, `b10a`); `aff3 ε b` is the spatial part.
* `polMap R` is (13); `M14`, `M15` are (14), (15); `rot12 s`, `rot14 s` are the rotations by sπ in the (u₁, u₂) and
  (u₁, u₄) planes; `dsPol R ϑ v` is the spatial part of (7) along v.
-/

namespace Einstein1918.Energiesatz

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt pd)

/-- (16), p. 455, "𝔘^ν_σ = 𝔗^ν_σ + (𝔱^ν_σ)₁ + (𝔱^ν_σ)₂", with the matter density 𝔗^ν_σ given as any array of
functions `T ν σ`. -/
noncomputable def Ucx (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (ν σ : Fin 4)
    (y : Pt) : ℝ :=
  T ν σ y + t1 κ lam g ν σ y + t2 κ g ν σ y

/-- J_σ of p. 450, "Wir wollen das in (3) auftretende Integral mit J_σ bezeichnen": ∫ 𝔘⁴_σ dx₁dx₂dx₃ over the spatial
region Ω at the time t, for a complex U (`U ν σ` is 𝔘^ν_σ). -/
noncomputable def Jsig (U : Fin 4 → Fin 4 → Pt → ℝ) (Ω : Set (Fin 3 → ℝ)) (σ : Fin 4) (t : ℝ) : ℝ :=
  JN Ω (U 3 σ) t

/-- ∂𝔘¹_σ/∂x₁ + ∂𝔘²_σ/∂x₂ + ∂𝔘³_σ/∂x₃ at x, the integrand of the »Randbedingung« of p. 453. -/
noncomputable def SpDiv (U : Fin 4 → Fin 4 → Pt → ℝ) (σ : Fin 4) (x : Pt) : ℝ :=
  ∑ i : Fin 3, pd (U (Fin.castSucc i) σ) (Fin.castSucc i) x

/-- (1), p. 449, "∂𝔘^ν_σ/∂x_ν = 0", at every point (ξ, t) with ξ ∈ Ω and t ∈ I, each 𝔘^ν_σ differentiable there. -/
def Law1 (U : Fin 4 → Fin 4 → Pt → ℝ) (Ω : Set (Fin 3 → ℝ)) (I : Set ℝ) (σ : Fin 4) : Prop :=
  ∀ ξ ∈ Ω, ∀ t ∈ I, (∀ ν, DifferentiableAt ℝ (U ν σ) (pt3 ξ t)) ∧ ∑ ν, pd (U ν σ) ν (pt3 ξ t) = 0

/-- The »Randbedingung« of p. 453 at the time t, "wenn das Integral über ∂𝔘¹_σ/∂x₁ + ∂𝔘²_σ/∂x₂ + ∂𝔘³_σ/∂x₃
verschwindet": the integrand is integrable over Ω and its integral is 0. -/
def Rand (U : Fin 4 → Fin 4 → Pt → ℝ) (Ω : Set (Fin 3 → ℝ)) (σ : Fin 4) (t : ℝ) : Prop :=
  IntegrableOn (fun ξ => SpDiv U σ (pt3 ξ t)) Ω ∧ ∫ ξ in Ω, SpDiv U σ (pt3 ξ t) = 0

/-- What the integration of (1) over Ω needs besides (1) and the »Randbedingung«: at every time of I, 𝔘⁴_σ is
integrable over Ω and ∂𝔘⁴_σ/∂x₄ is a.e.-strongly measurable there, and one integrable function bounds |∂𝔘⁴_σ/∂x₄| at
every point of Ω × I. -/
def RegJ (U : Fin 4 → Fin 4 → Pt → ℝ) (Ω : Set (Fin 3 → ℝ)) (I : Set ℝ) (σ : Fin 4) : Prop :=
  (∀ t ∈ I, IntegrableOn (fun ξ => U 3 σ (pt3 ξ t)) Ω) ∧
  (∀ t ∈ I, AEStronglyMeasurable (fun ξ => pd (U 3 σ) 3 (pt3 ξ t)) (volume.restrict Ω)) ∧
  ∃ F : (Fin 3 → ℝ) → ℝ, IntegrableOn F Ω ∧ ∀ ξ ∈ Ω, ∀ t ∈ I, |pd (U 3 σ) 3 (pt3 ξ t)| ≤ F ξ

/-- The hypotheses of the integral law (3) on Ω × I: (1), the »Randbedingung« at every time of I, and `RegJ`. -/
def IntLaw (U : Fin 4 → Fin 4 → Pt → ℝ) (Ω : Set (Fin 3 → ℝ)) (I : Set ℝ) (σ : Fin 4) : Prop :=
  Law1 U Ω I σ ∧ (∀ t ∈ I, Rand U Ω σ t) ∧ RegJ U Ω I σ

/-- The open coordinate region of (8), p. 453: ϑ₁ and ϑ₂ between 0 and π, ϑ₃ between 0 and 2π. -/
noncomputable def boxPol : Set (Fin 3 → ℝ) := Set.univ.pi fun i => Set.Ioo 0 (![Real.pi, Real.pi, 2 * Real.pi] i)

/-- ε is a vector of signs. -/
def SignVec (ε : Fin 4 → ℝ) : Prop := ∀ μ, ε μ = 1 ∨ ε μ = -1

/-- The substitution x′_μ = ε_μ x_μ + b_μ. -/
def affE (ε b : Fin 4 → ℝ) (x : Pt) : Pt := fun μ => ε μ * x μ + b μ

/-- Its inverse for ε = ±1, x_μ = ε_μ (x′_μ − b_μ). -/
def affI (ε b : Fin 4 → ℝ) (x : Pt) : Pt := fun μ => ε μ * (x μ - b μ)

/-- The field in the new chart: g′_μν(x′) = (∂x_α/∂x′_μ)(∂x_β/∂x′_ν) g_αβ(x) = ε_μ ε_ν g_μν(x), x = `affI ε b x′`. -/
def gTr (ε b : Fin 4 → ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => ε μ * ε ν * g (affI ε b x) μ ν

/-- The matter density in the new chart, ε_ν ε_σ 𝔗^ν_σ(x) (the density weight is |det| = 1). -/
def TTr (ε b : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (ν σ : Fin 4) (x : Pt) : ℝ :=
  ε ν * ε σ * T ν σ (affI ε b x)

/-- dx′_μ/ds = ε_μ dx_μ/ds. -/
def uTr (ε u : Fin 4 → ℝ) : Fin 4 → ℝ := fun μ => ε μ * u μ

/-- The spatial part of x′ = εx + b, on x₁, x₂, x₃. -/
def aff3 (ε b : Fin 4 → ℝ) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => ε (Fin.castSucc i) * ξ i + b (Fin.castSucc i)

/-- The signs of (10), p. 454: ϑ′₁ = π − ϑ₁, ϑ′₂ = π − ϑ₂, ϑ′₃ = ϑ₃, t′ = t. -/
def eps10 : Fin 4 → ℝ := ![-1, -1, 1, 1]

/-- The shift of (10). -/
noncomputable def b10 : Fin 4 → ℝ := ![Real.pi, Real.pi, 0, 0]

/-- The signs of (10a), p. 454: ϑ′₁ = π − ϑ₁, ϑ′₂ = ϑ₂, ϑ′₃ = 2π − ϑ₃, t′ = t. -/
def eps10a : Fin 4 → ℝ := ![-1, 1, -1, 1]

/-- The shift of (10a). -/
noncomputable def b10a : Fin 4 → ℝ := ![Real.pi, 0, 2 * Real.pi, 0]

/-- (13), p. 455: u₁ = R cos ϑ₁, u₂ = R sin ϑ₁ cos ϑ₂, u₃ = R sin ϑ₁ sin ϑ₂ cos ϑ₃, u₄ = R sin ϑ₁ sin ϑ₂ sin ϑ₃. -/
noncomputable def polMap (R : ℝ) (ϑ : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![R * Real.cos (ϑ 0), R * Real.sin (ϑ 0) * Real.cos (ϑ 1), R * Real.sin (ϑ 0) * Real.sin (ϑ 1) * Real.cos (ϑ 2),
    R * Real.sin (ϑ 0) * Real.sin (ϑ 1) * Real.sin (ϑ 2)]

/-- (14), p. 455: u′₁ = −u₁, u′₂ = −u₂, u′₃ = u₃, u′₄ = u₄. -/
def M14 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, -1, 1, 1]

/-- (15), p. 455: u′₁ = −u₁, u′₂ = u₂, u′₃ = u₃, u′₄ = −u₄. -/
def M15 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, -1]

/-- The rotation by sπ in the (u₁, u₂) plane. -/
noncomputable def rot12 (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos (s * Real.pi), -Real.sin (s * Real.pi), 0, 0; Real.sin (s * Real.pi), Real.cos (s * Real.pi), 0, 0;
     0, 0, 1, 0; 0, 0, 0, 1]

/-- The rotation by sπ in the (u₁, u₄) plane. -/
noncomputable def rot14 (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos (s * Real.pi), 0, 0, -Real.sin (s * Real.pi); 0, 1, 0, 0; 0, 0, 1, 0;
     Real.sin (s * Real.pi), 0, 0, Real.cos (s * Real.pi)]

/-- The spatial part of (7) along v at ϑ: R²[v₁² + sin²ϑ₁ v₂² + sin²ϑ₁ sin²ϑ₂ v₃²]. -/
noncomputable def dsPol (R : ℝ) (ϑ v : Fin 3 → ℝ) : ℝ :=
  R ^ 2 * (v 0 ^ 2 + Real.sin (ϑ 0) ^ 2 * v 1 ^ 2 + Real.sin (ϑ 0) ^ 2 * Real.sin (ϑ 1) ^ 2 * v 2 ^ 2)

end Einstein1918.Energiesatz
