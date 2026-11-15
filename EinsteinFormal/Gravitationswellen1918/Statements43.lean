import EinsteinFormal.Gravitationswellen1918.Defs43

/-!
# Statements: *Über Gravitationswellen* (1918), § 5, pp. 164–166, leg 43

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 154–167 (Gesamtsitzung of 14
February 1918, communicated 31 January). § 5 "Einwirkung von Gravitationswellen auf mechanische Systeme": every display
of p. 165, the momentum-energy equation of matter, its integral at μ = 4, (31), (32), (33), (34), as printed, with the
sentences between them, the first sentences of § 5 (p. 164) and its last sentence (p. 166), quoted, in whole or in part,
in the docstrings or below among what is not formalized.

Readings, stated once (those of legs 39–42 hold):
* The matter equation. 𝔗_μ^σ (`Tm μ σ`) and 𝔗_ϱσ (`Tl ϱ σ`) are taken as separate fields and the g^ϱσ as an
  array-valued field (`gup`); `matEq` is the left side with x₄ = it (`pdx`). The relation 𝔗_μ^σ = Σ_α g^σα 𝔗_μα is used
  only where it is stated (`EqMatter165` (iii), (iv)). "Diese integrieren wir bei konstantem x₄ über das ganze System":
  `vint` at the time t, for 𝔗_μ^σ C¹ and 0 outside |x| ≤ a at every time. "die Energie E des ganzen materiellen
  Systems" is `vint (Tm 3 3)`.
* "beschränkt sich rechter Hand auf die Beibehaltung der Glieder zweiter Größenordnung": a scale ε, with
  g_ϱσ = −δ_ϱσ + εγ_ϱσ and 𝔗_ϱσ = εT_ϱσ + ε²S_ϱσ (S arbitrary: the T of (31) is the first-order part of 𝔗); the g^ϱσ
  are a C¹ field with (−1 + εγ) g^ϱσ = 1 at every point; the second-order terms are the limit of the right side divided
  by ε² as ε → 0 (`Eq31` (iii)), and the same limit of (dE/dt)/ε² (`Eq31` (iv)).
* "eine örtlich langsam veränderliche Funktion": ∂γ/∂t constant over the system (`Eq33` (i)), or Lipschitz in x over it
  with constant L (`Eq33` (ii)); "einer Gravitationswelle von — gegen die Ausdehnung des Systems — großer Wellenlänge":
  the wave b(t − x₁) with |b″| ≤ M₂ (`Eq33` (iii)). (33) takes ∂γ/∂t at the origin, where the system of § 4 has its
  centre of mass ("dessen Schwerpunkt dauernd mit dem Koordinatenursprung zusammenfalle").
* Σ_ϱσ in (31) and (33) runs over all ordered pairs ϱσ, as in the contraction ½ Σ_ϱσ ∂g^ϱσ/∂x_μ 𝔗_ϱσ of the matter
  equation (`rhs31`, `rhs33`).
* "nur die Komponente γ₂₃ (= γ′₂₃) des Gravitationsfeldes von Null verschieden": the wave along x₁ with γ₂₃ = γ₃₂ = b, a
  function of t − x₁ (`waveTT (fun _ => 0) b`), symmetric, as p. 160's count of six constants implies the γ_ϱσ of the
  paper are (`EqSix160` (i)). "eine Energie transportierende": t₄₁ of (9) (leg 41's `t9x`). The field with only the
  entry 2, 3 (`lit23 b`, the pair 2, 3 counted once) is a control.
* "wegen (22)": leg 42's reading of (22), an isolated system (`isoSys`) with the momentum and energy equations
  (`divT = 0`) and T₄₄ = −ρ, ρ real; the zeroth-order system is flat-conserved, the second order kept on the right.
* "Bei gegebener Welle und gegebenem mechanischen Vorgang ist hiernach die der Welle entzogene Energie durch Integration
  ermittelbar": E(t₁) − E(t₀) as the integral of (34) (`EqIntegrate166`).

Not formalized here: "Der Vollständigkeit halber wollen wir auch kurz überlegen, inwiefern Energie von
Gravitationswellen auf mechanische Systeme übergehen kann" and "Um die Energieaufnahme des Systems kennen zu lernen"
(the aim); the part (γ_ϱσ)_v as the field of the system itself (it is not computed; `Eq32` splits (31) for any two
parts); "Dieser interessiert uns hier allein" (the choice); "die der Welle entzogene Energie" as a loss of the wave (no
balance of the wave's energy with t₄₁ is formalized: E(t₁) − E(t₀) is the energy the system gains); the first integral
of the split as the energy coming from the wave; the conditions of § 4 (the centre of mass at the origin, the slow
motion), which `isoSys` does not have; an actual smallness of the error of (33); a nonzero transport of energy by the
wave.
-/

namespace Einstein1918.Gravitationswellen

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt)

/-- p. 165, "Um die Energieaufnahme des Systems kennen zu lernen, knüpfen wir an die Impuls-Energie-Gleichung der
Materie an Σ_σ ∂𝔗_μ^σ/∂x_σ + ½ Σ_ϱσ ∂g^ϱσ/∂x_μ 𝔗_ϱσ = 0. Diese integrieren wir bei konstantem x₄ über das ganze System
und erhalten für μ = 4 (Energiesatz) d/dx₄ {∫𝔗₄⁴ dV} = −½ ∫dV Σ_ϱσ ∂g^ϱσ/∂x₄ 𝔗_ϱσ. Das Integral der linken Seite ist die
Energie E des ganzen materiellen Systems. Links steht also die zeitliche Zunahme dieser Energie. Führt man die
Differentiationen nach der reellen Zeit aus": for 𝔗_μ^σ C¹ and 0 outside |x| ≤ a at every time, with the equation at μ =
4 (nothing is assumed of the g^ϱσ or the 𝔗_ϱσ), (i) the integrated row; (ii) with the real time, dE/dt = −½ ∫ Σ_ϱσ
∂g^ϱσ/∂t 𝔗_ϱσ dV; and at g^ϱσ = −δ_ϱσ with 𝔗_μ^σ = Σ_α g^σα 𝔗_μα, (iii) ∫𝔗₄⁴ dV = ∫ρ dV, both as Lean's integrals, when
𝔗₄₄ = −ρ, and (iv) the left side of the equation is −Σ_ν ∂𝔗_μν/∂x_ν. -/
def EqMatter165 : Prop :=
  (∀ (Tm Tl : Fin 4 → Fin 4 → Pt → ℂ) (gup : Pt → Matrix (Fin 4) (Fin 4) ℂ) (a : ℝ),
    (∀ μ σ, ContDiff ℝ 1 (Tm μ σ)) → (∀ μ σ (x : Sp) (s : ℝ), a < ‖x‖ → Tm μ σ (pt3 x s) = 0) →
    (∀ y, matEq Tm gup Tl 3 y = 0) → ∀ t : ℝ,
      dx4 (vint (Tm 3 3)) t = -(1 / 2) * vint (fun y => ∑ ϱ, ∑ σ, pdx (fun z => gup z ϱ σ) 3 y * Tl ϱ σ y) t
      ∧ deriv (vint (Tm 3 3)) t = -(1 / 2) * vint (fun y => ∑ ϱ, ∑ σ, pdc (fun z => gup z ϱ σ) 3 y * Tl ϱ σ y) t)
  ∧ ∀ (Tm Tl : Fin 4 → Fin 4 → Pt → ℂ) (gup : Pt → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ y, gup y = -1) → (∀ μ σ y, Tm μ σ y = ∑ α, gup y σ α * Tl μ α y) →
      (∀ (ρ : Pt → ℝ), (∀ y, Tl 3 3 y = -(ρ y : ℂ)) → ∀ t, vint (Tm 3 3) t = vint (fun y => (ρ y : ℂ)) t)
      ∧ ∀ μ y, matEq Tm gup Tl μ y = -divT Tl μ y

/-- p. 165, "Führt man die Differentiationen nach der reellen Zeit aus und beschränkt sich rechter Hand auf die
Beibehaltung der Glieder zweiter Größenordnung, so erhält man dE/dt = ½ ∫dV Σ_ϱσ (∂γ_ϱσ/∂t T_ϱσ) (31)": (i) the inverse
of −1 + εG is −1 − εG up to the exact remainder ε²G²(−1 + εG)⁻¹; (ii) for C¹ fields with (−1 + εγ) g = 1, ∂g^ϱσ/∂z_c =
−ε (g ∂γ/∂z_c g)^ϱσ in the real coordinates z = (x₁, x₂, x₃, t); (iii) with γ C¹, T and S continuous and 0 outside |x| ≤
a, and for 0 < |ε| < ε₀ a C¹ field g^ϱσ(ε) inverse to −1 + εγ at every point, −½ ∫ Σ_ϱσ ∂g^ϱσ(ε)/∂t (εT_ϱσ + ε²S_ϱσ) dV
divided by ε² tends to the right side of (31) as ε → 0; (iv) so does (dE/dt)/ε², for 𝔗_μ^σ(ε) C¹, 0 outside |x| ≤ a,
with the matter equation for g^ϱσ(ε) and 𝔗_ϱσ = εT_ϱσ + ε²S_ϱσ. -/
def Eq31 : Prop :=
  (∀ (G : Matrix (Fin 4) (Fin 4) ℂ) (ε : ℂ), IsUnit (-1 + ε • G).det →
    (-1 + ε • G)⁻¹ = -1 - ε • G + ε ^ 2 • (G * G * (-1 + ε • G)⁻¹))
  ∧ (∀ (γ g : Pt → Matrix (Fin 4) (Fin 4) ℂ) (ε : ℝ), (∀ ϱ σ, ContDiff ℝ 1 fun z => γ z ϱ σ) →
      (∀ ϱ σ, ContDiff ℝ 1 fun z => g z ϱ σ) → (∀ y, (-1 + (ε : ℂ) • γ y) * g y = 1) →
      ∀ (c : Fin 4) (y : Pt) (ϱ σ : Fin 4),
        pdc (fun z => g z ϱ σ) c y = -(ε : ℂ) * (g y * Matrix.of (fun α β => pdc (fun z => γ z α β) c y) * g y) ϱ σ)
  ∧ ∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (T S : Fin 4 → Fin 4 → Pt → ℂ) (gup : ℝ → Pt → Matrix (Fin 4) (Fin 4) ℂ)
      (a ε₀ : ℝ), 0 < ε₀ → (∀ ϱ σ, ContDiff ℝ 1 fun z => γ z ϱ σ) → (∀ ϱ σ, Continuous (T ϱ σ)) →
      (∀ ϱ σ, Continuous (S ϱ σ)) → (∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0 ∧ S ϱ σ (pt3 x s) = 0) →
      (∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ →
        (∀ ϱ σ, ContDiff ℝ 1 fun z => gup ε z ϱ σ) ∧ ∀ y, (-1 + (ε : ℂ) • γ y) * gup ε y = 1) → ∀ t : ℝ,
        Tendsto (fun ε : ℝ => -(1 / 2) * vint (fun y => ∑ ϱ, ∑ σ, pdc (fun z => gup ε z ϱ σ) 3 y
            * ((ε : ℂ) * T ϱ σ y + (ε : ℂ) ^ 2 * S ϱ σ y)) t / (ε : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 (rhs31 γ T t))
        ∧ ∀ Tm : ℝ → Fin 4 → Fin 4 → Pt → ℂ,
          (∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ → (∀ μ σ, ContDiff ℝ 1 (Tm ε μ σ))
            ∧ (∀ μ σ (x : Sp) (s : ℝ), a < ‖x‖ → Tm ε μ σ (pt3 x s) = 0)
            ∧ ∀ μ y, matEq (Tm ε) (gup ε) (fun ϱ σ z => (ε : ℂ) * T ϱ σ z + (ε : ℂ) ^ 2 * S ϱ σ z) μ y = 0) →
          Tendsto (fun ε : ℝ => deriv (vint (Tm ε 3 3)) t / (ε : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 (rhs31 γ T t))

/-- p. 165, "Nun können wir die das Gravitationsfeld darstellenden γ_ϱσ in einen der einfallenden Welle entsprechenden
Anteil (γ_ϱσ)_w und in einen Bestandteil (γ_ϱσ)_v spalten, gemäß der Gleichung γ_ϱσ = (γ_ϱσ)_w + (γ_ϱσ)_v (32).
Demgemäß spaltet sich das Integral der rechten Seite von (31) in eine Summe von zwei Integralen, von denen das erste den
Energiezuwachs ausdrückt, der aus der Welle stammt": for C¹ parts and T continuous and 0 outside |x| ≤ a, the right
sides of (31) and of (33) for γ_w + γ_v are the sums of those for γ_w and for γ_v. -/
def Eq32 : Prop :=
  ∀ (γw γv : Pt → Matrix (Fin 4) (Fin 4) ℂ) (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ),
    (∀ ϱ σ, ContDiff ℝ 1 fun z => γw z ϱ σ) → (∀ ϱ σ, ContDiff ℝ 1 fun z => γv z ϱ σ) →
    (∀ ϱ σ, Continuous (T ϱ σ)) → (∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0) → ∀ t : ℝ,
      rhs31 (γw + γv) T t = rhs31 γw T t + rhs31 γv T t
      ∧ rhs33 (γw + γv) T t = rhs33 γw T t + rhs33 γv T t

/-- p. 165, "Dieser interessiert uns hier allein; wir wollen daher, um die Schreibweise nicht zu komplizieren, (31)
dahin interpretieren, daß dE/dt den aus der Welle allein stammenden Energiezuwachs und γ_ϱσ den oben mit (γ_ϱσ)_w
bezeichneten Anteil bedeuten soll. Dann ist γ_ϱσ eine örtlich langsam veränderliche Funktion, so daß wir setzen dürfen
dE/dt = ½ Σ_ϱσ ∂γ_ϱσ/∂t · ∫T_ϱσ dV (33)", with p. 165, "Dasselbe unterliege der Einwirkung einer
Gravitationswelle von — gegen die Ausdehnung des Systems — großer Wellenlänge": for T continuous and 0 outside
|x| ≤ a, (i) the right sides of (31) and (33) agree when ∂γ_ϱσ/∂t is the same over |x| ≤ a as at the origin;
(ii) for γ C¹ with |∂γ_ϱσ/∂t (x) − ∂γ_ϱσ/∂t (0)| ≤ L|x| over |x| ≤ a, they differ by at most ½ a L Σ_ϱσ ∫|T_ϱσ| dV;
(iii) for the wave γ₂₃ = γ₃₂ = b(t − x₁) with b C² and |b″| ≤ M₂, by at most ½ a M₂ (∫|T₂₃| dV + ∫|T₃₂| dV). -/
def Eq33 : Prop :=
  (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (T : Fin 4 → Fin 4 → Pt → ℂ) (a t : ℝ),
    (∀ ϱ σ, Continuous (T ϱ σ)) → (∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0) →
    (∀ ϱ σ (x : Sp), ‖x‖ ≤ a → pdc (fun z => γ z ϱ σ) 3 (pt3 x t) = pdc (fun z => γ z ϱ σ) 3 (pt3 0 t)) →
      rhs31 γ T t = rhs33 γ T t)
  ∧ (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (T : Fin 4 → Fin 4 → Pt → ℂ) (a L t : ℝ), 0 ≤ L →
    (∀ ϱ σ, ContDiff ℝ 1 fun z => γ z ϱ σ) → (∀ ϱ σ, Continuous (T ϱ σ)) →
    (∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0) →
    (∀ ϱ σ (x : Sp), ‖x‖ ≤ a →
      ‖pdc (fun z => γ z ϱ σ) 3 (pt3 x t) - pdc (fun z => γ z ϱ σ) 3 (pt3 0 t)‖ ≤ L * ‖x‖) →
      ‖rhs31 γ T t - rhs33 γ T t‖ ≤ 1 / 2 * a * L * ∑ ϱ, ∑ σ, ∫ x : Sp, ‖T ϱ σ (pt3 x t)‖)
  ∧ ∀ (b : ℝ → ℂ) (T : Fin 4 → Fin 4 → Pt → ℂ) (a M₂ t : ℝ), ContDiff ℝ 2 b → (∀ s, ‖deriv (deriv b) s‖ ≤ M₂) →
    (∀ ϱ σ, Continuous (T ϱ σ)) → (∀ ϱ σ (x : Sp) (s : ℝ), a < ‖x‖ → T ϱ σ (pt3 x s) = 0) →
      ‖rhs31 (waveTT (fun _ => 0) b) T t - rhs33 (waveTT (fun _ => 0) b) T t‖
        ≤ 1 / 2 * a * M₂ * ((∫ x : Sp, ‖T 1 2 (pt3 x t)‖) + ∫ x : Sp, ‖T 2 1 (pt3 x t)‖)

/-- p. 165, "Es sei die wirkende Welle eine Energie transportierende, in welcher nur die Komponente γ₂₃ (= γ′₂₃) des
Gravitationsfeldes von Null verschieden sei. Dann ist wegen (22) dE/dt = ½ ∂γ₂₃/∂t d²𝔍₂₃/dt² (34)": (i) γ′ = γ for the
array with γ₂₃ = γ₃₂ = B and all other entries 0, so γ₂₃ = γ′₂₃; (ii) the wave γ₂₃ = γ₃₂ = b(t − x₁) is symmetric and
its only nonzero entries are 2, 3 and 3, 2; (iii) t₄₁/i = b′²/2ϰ by (9), positive for a real profile with b′ ≠ 0 and ϰ >
0; and for an isolated system with the momentum and energy equations and T₄₄ = −ρ, at a time t where b is
differentiable, (iv) (34): the right side of (33) for the wave is ½ ∂γ₂₃/∂t 𝔍̈₂₃; the control: with the entry 2, 3 alone
(the pair 2, 3 counted once) it is ¼ ∂γ₂₃/∂t 𝔍̈₂₃; the wave is that field plus its transpose, and that field is
symmetric only where b = 0; and (v) beyond the print, for every γ without 4-components the right side of (33) is ¼ Σ_ij
∂γ_ij/∂t 𝔍̈_ij, and for the wave with γ₂₂ = −γ₃₃ = f(t − x₁) it is ½ ḟ (𝔍̈₂₂ − 𝔍̈₃₃)/2. -/
def Eq34 : Prop :=
  (∀ B : ℂ, prime3x (aProper 0 B) = aProper 0 B)
  ∧ (∀ (b : ℝ → ℂ) (z : Pt), (waveTT (fun _ => 0) b z)ᵀ = waveTT (fun _ => 0) b z
      ∧ ∀ μ ν, waveTT (fun _ => 0) b z μ ν ≠ 0 → (μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1))
  ∧ (∀ (b : ℝ → ℂ) (κ : ℝ) (y : Pt), DifferentiableAt ℝ b (y 3 - y 0) →
      t9x (waveTT (fun _ => 0) b) κ 3 0 y / Complex.I = deriv b (y 3 - y 0) ^ 2 / (2 * (κ : ℂ)))
  ∧ ∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (ρ : Pt → ℝ) (a : ℝ), isoSys T a → (∀ μ y, divT T μ y = 0) →
    (∀ y, T 3 3 y = -(ρ y : ℂ)) → ∀ t : ℝ,
      (∀ b : ℝ → ℂ, DifferentiableAt ℝ b t →
        rhs33 (waveTT (fun _ => 0) b) T t = 1 / 2 * deriv b t * ((deriv (deriv (Jm ρ 1 2)) t : ℝ) : ℂ)
        ∧ rhs33 (lit23 b) T t = 1 / 4 * deriv b t * ((deriv (deriv (Jm ρ 1 2)) t : ℝ) : ℂ)
        ∧ ∀ z : Pt, waveTT (fun _ => 0) b z = lit23 b z + (lit23 b z)ᵀ
          ∧ ((lit23 b z)ᵀ = lit23 b z ↔ b (z 3 - z 0) = 0))
      ∧ (∀ γ : Pt → Matrix (Fin 4) (Fin 4) ℂ, (∀ z μ, γ z μ 3 = 0 ∧ γ z 3 μ = 0) →
          rhs33 γ T t = 1 / 4 * ∑ i : Fin 3, ∑ j : Fin 3, pdc (fun z => γ z i.castSucc j.castSucc) 3 (pt3 0 t)
            * ((deriv (deriv (Jm ρ i j)) t : ℝ) : ℂ))
      ∧ ∀ f : ℝ → ℂ, DifferentiableAt ℝ f t →
          rhs33 (waveTT f (fun _ => 0)) T t
            = 1 / 2 * deriv f t * ((deriv (deriv (Jm ρ 1 1)) t - deriv (deriv (Jm ρ 2 2)) t : ℝ) : ℂ) / 2

/-- p. 166, "Bei gegebener Welle und gegebenem mechanischen Vorgang ist hiernach die der Welle entzogene Energie durch
Integration ermittelbar": for an isolated system with the momentum and energy equations and T₄₄ = −ρ, b C¹, and E with
dE/dt the right side of (33) for the wave γ₂₃ = γ₃₂ = b(t − x₁) at every time, E(t₁) − E(t₀) = ∫ ½ ∂γ₂₃/∂t 𝔍̈₂₃ dt
from t₀ to t₁. -/
def EqIntegrate166 : Prop :=
  ∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (ρ : Pt → ℝ) (a : ℝ), isoSys T a → (∀ μ y, divT T μ y = 0) →
    (∀ y, T 3 3 y = -(ρ y : ℂ)) → ∀ (b E : ℝ → ℂ), ContDiff ℝ 1 b →
      (∀ t, HasDerivAt E (rhs33 (waveTT (fun _ => 0) b) T t) t) → ∀ t₀ t₁ : ℝ,
        E t₁ - E t₀ = ∫ t in t₀..t₁, 1 / 2 * deriv b t * ((deriv (deriv (Jm ρ 1 2)) t : ℝ) : ℂ)

end Einstein1918.Gravitationswellen
