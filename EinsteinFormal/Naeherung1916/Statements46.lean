import EinsteinFormal.Naeherung1916.Defs46

/-!
# Statements: *Näherungsweise Integration der Feldgleichungen der Gravitation* (1916), § 2, pp. 692–693, leg 46

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1916, 688–696 (session of 22 June
1916). § 2 "Ebene Gravitationswellen": every display of pp. 692–693 from the heading of § 2 to that of § 3, (15), (16),
(17) (p. 692), the rows a)–f) and (18) (p. 693), as printed, with the sentences between them quoted, in whole or in
part, in the docstrings or below among what is not formalized.

Readings, stated once:
* x₄ = it with calculus, as in leg 41 (§ 3 of 1918 treats the same Ansatz): Lean's fourth coordinate is the real time
  t, a field is complex-valued, the paper's ∂/∂x₄ is (1/i) ∂/∂t (`pdx`), and ∂/∂t of the rows d)–f) and of (18) is the
  derivative along the real time (`pdc … 3`). (4), (6), (11) of this paper and (9) of 1918 are taken over in this
  form (`div5x`, `box6x`, `t11x`, `t9x`), the same expressions as in the real layer of legs 40 and 45.
* f is a real function of one real variable, taken at x₁ + ix₄ = x₁ − t; f′ is its derivative there. The α_μν are
  complex numbers, symmetric (γ′_μν = γ′_νμ) where (16) is written in the printed form and in the count of p. 692.
* The six types of (17) are read with p. 693: in each the entries not named in its conditions vanish, and every named
  entry has its symmetric partner (α₄₁ with α₁₄ in a), as the row a) of p. 693 writes it). Each type is a line of
  arrays, `typA v`, …, `typF v`, with the parameter v the entry α₁₄, α₂₄, α₃₄, α₂₂, α₂₃, α₃₃; "α₂₂ ≠ 0" of d) is
  v ≠ 0 for a wave of that type, a zero parameter in a superposition the absence of that type.
* "Energiestrom 𝔣_x = (1/i) t₄₁": the rows a)–f) and (18) are about (1/i) t₄₁ of (11), "Es ergibt sich aus (11)";
  the left symbol of (18) is printed as a 1 (an upright I) for the prose's 𝔣_x (typography).
* t of (9) of 1918 (`t9x`) is used for the comparison with the energy components corrected in 1918 (`EqCurrent693`
  (iii), `EqErr693`); it is not a reading of the 1916 text.
* Regularity, inline and at the point: f differentiable at x₁ − t for first derivatives, C² there for (6) and for the
  derivatives of the t_μσ.

Not formalized here: "Aus den Gleichungen (6) und (9) folgt, daß sich Gravitationsfelder stets mit der Geschwindigkeit
1, d. h. mit Lichtgeschwindigkeit, fortpflanzen" (the retarded integral (9); only the travel of the plane wave along
the positive x-axis, `Eq15` (ii)); "welche durch den Energiestrom 𝔣_x = (1/i) t₄₁ gemessen wird" (t₄₁/i as the energy
current, which p. 693's own sentence makes, the reading of p. 158 of 1918, not formalized in legs 40–41 either);
"Longitudinalwelle", "Transversalwellen", "einem neuartigen Symmetriecharakter" and "drei wesentlich verschiedene
Wellentypen" beyond the transformation laws of `EqTypes693`; the last display of p. 693, x₁ = R, x₂ = x₃ = 0, which
belongs to § 3 (leg 47); the nonzero membership of the types d)–f) (the Props characterize the lines of arrays, v = 0
included); the general plane field whose entries have different profiles; the constant profile, for which (4) imposes
nothing (`const_wave_4_6_not16`); that the choice of coordinates used here has "keine entsprechende im allgemeinen
Falle" (p. 692). -/

namespace Einstein1916.Naeherung

open Matrix Finset
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (delta)
open Einstein1918.Gravitationswellen (pdx pdc cw xE wave14 div5x box6x trx t9x gp20)

/-- p. 692, (15), "Ebene, nach der positiven x-Achse fortschreitende Gravitationswellen sind daher durch den Ansatz zu
finden γ′_μν = α_μν f(x₁ + ix₄) = α_μν f(x − t). Dabei sind die α_μν Konstante; f ist eine Funktion des Arguments
x − t. Ist der betrachtete Raum frei von Materie, d. h. verschwinden die T_μν, so sind die Gleichungen (6) durch diesen
Ansatz erfüllt": (i) x₁ + ix₄ = x₁ − t at every point; (ii) the wave (15) is the same at z and at z moved by s along x₁
and by s in t: it advances along the positive x-axis with the speed 1; (iii) for f C² at x₁ − t, (15) satisfies (6)
with T_μν = 0 there, for every α. -/
def Eq15 : Prop :=
  (∀ z : Pt, xE z 0 + Complex.I * xE z 3 = ((z 0 - z 3 : ℝ) : ℂ))
  ∧ (∀ (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (z : Pt) (s : ℝ),
      wave14 α f (z + s • (Pi.single 0 1 + Pi.single 3 1)) = wave14 α f z)
  ∧ ∀ (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt), ContDiffAt ℝ 2 f (y 0 - y 3) →
      ∀ μ ν : Fin 4, box6x (wave14 α f) μ ν y = 0

/-- p. 692, (16), "Die Gleichungen (4) liefern zwischen den α_μν die Beziehungen α₁₁ + iα₁₄ = 0, α₁₂ + iα₂₄ = 0, α₁₃ +
iα₃₄ = 0, α₁₄ + iα₄₄ = 0": (i) for symmetric α and f differentiable at x₁ − t, the left side of (4), Σ_ν ∂γ′_μν/∂x_ν,
for (15) is the μ-th row of (16) as printed times f′, so where f′ ≠ 0, (4) holds for (15) exactly when (16) does; (ii)
the printed form needs the symmetry: for the array with α₁₂ = 1 and every other entry 0, (4) holds for every f
differentiable at x₁ − t (for every f, `a12N_div_every_f`), and the second row of (16) is 1. -/
def Eq16 : Prop :=
  (∀ (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt), αᵀ = α → DifferentiableAt ℝ f (y 0 - y 3) →
    (∀ μ : Fin 4, div5x (wave14 α f) μ y = rows16 α μ * ((deriv f (y 0 - y 3) : ℝ) : ℂ))
    ∧ (deriv f (y 0 - y 3) ≠ 0 → ((∀ μ : Fin 4, div5x (wave14 α f) μ y = 0) ↔ ∀ μ : Fin 4, rows16 α μ = 0)))
  ∧ ∀ (f : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ f (y 0 - y 3) →
      (∀ μ : Fin 4, div5x (wave14 a12N f) μ y = 0) ∧ rows16 a12N 1 = 1

/-- p. 692, "Von den 10 Konstanten α_μν sind daher nur 6 frei wählbar": (i) a symmetric α is given freely by its ten
entries α_μν with μ ≤ ν: for any numbers a_μν there is exactly one symmetric α with α_μν = a_μν for μ ≤ ν; (ii) for
any six complex numbers there is exactly one symmetric α with (16) having them as α₁₄, α₂₄, α₃₄, α₂₂, α₂₃, α₃₃. -/
def EqSix692 : Prop :=
  (∀ a : Fin 4 → Fin 4 → ℂ, ∃! α : Matrix (Fin 4) (Fin 4) ℂ, αᵀ = α ∧ ∀ μ ν : Fin 4, μ ≤ ν → α μ ν = a μ ν)
  ∧ ∀ a14 a24 a34 a22 a23 a33 : ℂ, ∃! α : Matrix (Fin 4) (Fin 4) ℂ,
      αᵀ = α ∧ (∀ μ : Fin 4, rows16 α μ = 0)
      ∧ α 0 3 = a14 ∧ α 1 3 = a24 ∧ α 2 3 = a34 ∧ α 1 1 = a22 ∧ α 1 2 = a23 ∧ α 2 2 = a33

/-- p. 692, (17), "Wir können die allgemeinste Welle der betrachteten Art daher aus Wellen von folgenden 6 Typen
superponieren: a) α₁₁ + iα₁₄ = 0, α₁₄ + iα₄₄ = 0; b) α₁₂ + iα₂₄ = 0; c) α₁₃ + iα₃₄ = 0; d) α₂₂ ≠ 0; e) α₂₃ ≠ 0;
f) α₃₃ ≠ 0", and p. 693, "Diese Angaben sind so aufzufassen, daß für jeden Typ die in seinen Bedingungen nicht
explizite genannten α_μν verschwinden; im Typ a sind also nur α₁₁, α₁₄, α₄₄ von null verschieden usw.": (i) a
symmetric α whose entries other than α₁₁, α₁₄, α₄₁, α₄₄ vanish satisfies the two conditions of a) exactly when it is
`typA` of its α₁₄; one whose entries other than α₁₂, α₂₁, α₂₄, α₄₂ vanish satisfies b) exactly when it is `typB` of
its α₂₄; likewise c) with α₁₃, α₃₁, α₃₄, α₄₃ and `typC`; one whose entries other than α₂₂ vanish is `typD` of its α₂₂,
likewise e) with α₂₃, α₃₂ and f) with α₃₃; (ii) every array of the six types is symmetric and satisfies (16);
(iii) every symmetric α with (16) is `sum17` of (α₁₄, α₂₄, α₃₄, α₂₂, α₂₃, α₃₃), and `sum17` determines its six
parameters: the superposition is unique; (iv) the wave (15) of a sum of arrays is the sum of their waves. -/
def Eq17 : Prop :=
  (∀ α : Matrix (Fin 4) (Fin 4) ℂ, αᵀ = α →
    ((∀ μ ν : Fin 4, (μ, ν) ∉ ({(0, 0), (0, 3), (3, 0), (3, 3)} : Finset (Fin 4 × Fin 4)) → α μ ν = 0) →
      ((α 0 0 + Complex.I * α 0 3 = 0 ∧ α 0 3 + Complex.I * α 3 3 = 0) ↔ α = typA (α 0 3)))
    ∧ ((∀ μ ν : Fin 4, (μ, ν) ∉ ({(0, 1), (1, 0), (1, 3), (3, 1)} : Finset (Fin 4 × Fin 4)) → α μ ν = 0) →
      (α 0 1 + Complex.I * α 1 3 = 0 ↔ α = typB (α 1 3)))
    ∧ ((∀ μ ν : Fin 4, (μ, ν) ∉ ({(0, 2), (2, 0), (2, 3), (3, 2)} : Finset (Fin 4 × Fin 4)) → α μ ν = 0) →
      (α 0 2 + Complex.I * α 2 3 = 0 ↔ α = typC (α 2 3)))
    ∧ ((∀ μ ν : Fin 4, (μ, ν) ≠ (1, 1) → α μ ν = 0) → α = typD (α 1 1))
    ∧ ((∀ μ ν : Fin 4, (μ, ν) ∉ ({(1, 2), (2, 1)} : Finset (Fin 4 × Fin 4)) → α μ ν = 0) → α = typE (α 1 2))
    ∧ ((∀ μ ν : Fin 4, (μ, ν) ≠ (2, 2) → α μ ν = 0) → α = typF (α 2 2)))
  ∧ (∀ v : ℂ, ∀ X ∈ ({typA v, typB v, typC v, typD v, typE v, typF v} : Set (Matrix (Fin 4) (Fin 4) ℂ)),
      Xᵀ = X ∧ ∀ μ : Fin 4, rows16 X μ = 0)
  ∧ (∀ α : Matrix (Fin 4) (Fin 4) ℂ, αᵀ = α → (∀ μ : Fin 4, rows16 α μ = 0) →
      α = sum17 ![α 0 3, α 1 3, α 2 3, α 1 1, α 1 2, α 2 2])
  ∧ (∀ u w : Fin 6 → ℂ, sum17 u = sum17 w → u = w)
  ∧ ∀ (α β : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (z : Pt), wave14 (α + β) f z = wave14 α f z + wave14 β f z

/-- p. 693, "Den Symmetrieeigenschaften nach entspricht Typ a einer Longitudinalwelle, die Typen b und c
Transversalwellen, während die Typen d, e, f einem neuartigen Symmetriecharakter entsprechen. Die Typen b und c
unterscheiden sich nicht im Wesen, sondern nur durch ihre Orientierung gegen die y- und z-Achse voneinander, ebenso die
Typen d, e, f, so daß eigentlich drei wesentlich verschiedene Wellentypen existieren", read through the rotations about
the direction of propagation, x = Λx′ with Λ = `rotX θ`, under which an array α goes into Λᵀ α Λ (the law of `Eq1` (ii)
of leg 45 and of leg 41's `EqTypes161` (iii)): (i) ΛᵀΛ = 1; (ii) type a is unchanged by every rotation; (iii) the
parameters (u, v) of types b and c turn by −θ, as a vector in the plane of y and z; (iv) for types d, e, f the sum α₂₂ +
α₃₃ is unchanged and ((α₂₂ − α₃₃)/2, α₂₃) turns by −2θ, with no entry with an index 1 or 4; (v) at θ = π/2, b goes into
c (u into −u) and c into b, d into f and f into d; (vi) at θ = π/4, e with α₂₃ = u goes into the superposition of d and
f with α₂₂ = u, α₃₃ = −u; (vii) for every Λ with ΛᵀΛ = 1 (the Lorentz transformations with x₄ = it among them) and v ≠
0, Λᵀ α Λ of a wave of type d or f with parameter v is no array of type e (the trace α₁₁ + α₂₂ + α₃₃ + α₄₄ is kept, v
against 0): "ebenso die Typen d, e, f" holds for d and f, not for e. -/
def EqTypes693 : Prop :=
  (∀ θ : ℝ, (rotX θ)ᵀ * rotX θ = 1)
  ∧ (∀ (θ : ℝ) (v : ℂ), (rotX θ)ᵀ * typA v * rotX θ = typA v)
  ∧ (∀ (θ : ℝ) (u v : ℂ), (rotX θ)ᵀ * (typB u + typC v) * rotX θ
      = typB (u * Real.cos θ + v * Real.sin θ) + typC (-u * Real.sin θ + v * Real.cos θ))
  ∧ (∀ (θ : ℝ) (a b c : ℂ), (rotX θ)ᵀ * (typD a + typE b + typF c) * rotX θ
      = typD ((a + c) / 2 + ((a - c) / 2 * Real.cos (2 * θ) + b * Real.sin (2 * θ)))
        + typE (-((a - c) / 2) * Real.sin (2 * θ) + b * Real.cos (2 * θ))
        + typF ((a + c) / 2 - ((a - c) / 2 * Real.cos (2 * θ) + b * Real.sin (2 * θ))))
  ∧ (∀ u : ℂ, (rotX (Real.pi / 2))ᵀ * typB u * rotX (Real.pi / 2) = typC (-u)
      ∧ (rotX (Real.pi / 2))ᵀ * typC u * rotX (Real.pi / 2) = typB u
      ∧ (rotX (Real.pi / 2))ᵀ * typD u * rotX (Real.pi / 2) = typF u
      ∧ (rotX (Real.pi / 2))ᵀ * typF u * rotX (Real.pi / 2) = typD u)
  ∧ (∀ u : ℂ, (rotX (Real.pi / 4))ᵀ * typE u * rotX (Real.pi / 4) = typD u + typF (-u))
  ∧ ∀ Λ : Matrix (Fin 4) (Fin 4) ℂ, Λᵀ * Λ = 1 → ∀ v u : ℂ, v ≠ 0 →
      Λᵀ * typD v * Λ ≠ typE u ∧ Λᵀ * typF v * Λ ≠ typE u

/-- p. 693, "Uns interessiert in erster Linie die von diesen Wellen transportierte Energie, welche durch den
Energiestrom 𝔣_x = (1/i) t₄₁ gemessen wird. Es ergibt sich aus (11) für die einzelnen Typen": t_μσ of (11) for the
wave (15). (i) For every α and f differentiable at x₁ − t, t_μσ = c_μ c_σ f′² Σ_αβ α_αβ²/4ϰ (c = (1, 0, 0, i)), the sum
over all sixteen ordered pairs (α, β), so (1/i) t₄₁ = f′²/4ϰ · Σ_αβ α_αβ², and every t_μσ with an index 2 or 3 is 0;
(ii) where f is C² at x₁ − t, the t_μσ satisfy (10) with T_μν = 0; (iii) for every field, t_μσ of (9) of 1918 is t_μσ
of (11) less its terms in γ′ = Σ_α γ′_αα, (½ ∂γ′/∂x_μ ∂γ′/∂x_σ − ¼ δ_μσ Σ_λ (∂γ′/∂x_λ)²)/4ϰ. -/
def EqCurrent693 : Prop :=
  (∀ (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (κ : ℝ) (y : Pt), DifferentiableAt ℝ f (y 0 - y 3) →
    (∀ μ σ : Fin 4, t11x (wave14 α f) κ μ σ y
      = cw μ * cw σ * ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 * (∑ a, ∑ b, α a b ^ 2) / (4 * (κ : ℂ)))
    ∧ t11x (wave14 α f) κ 3 0 y / Complex.I
      = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ)) * ∑ a, ∑ b, α a b ^ 2
    ∧ ∀ μ σ : Fin 4, (μ = 1 ∨ μ = 2 ∨ σ = 1 ∨ σ = 2) → t11x (wave14 α f) κ μ σ y = 0)
  ∧ (∀ (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (κ : ℝ) (y : Pt), ContDiffAt ℝ 2 f (y 0 - y 3) →
      ∀ μ : Fin 4, ∑ σ, pdx (t11x (wave14 α f) κ μ σ) σ y = 0)
  ∧ ∀ (Γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (κ : ℝ) (μ σ : Fin 4) (y : Pt),
      t9x Γ κ μ σ y = t11x Γ κ μ σ y
        - (1 / 2 * pdx (trx Γ) μ y * pdx (trx Γ) σ y
            - 1 / 4 * (delta μ σ : ℂ) * ∑ l, pdx (trx Γ) l y ^ 2) / (4 * (κ : ℂ))

/-- p. 693, the rows a)–f), "a) (1/i) t₄₁ = f′²/4ϰ (α₁₁² + α₁₄² + α₄₁² + α₄₄²) = 0, b) (1/i) t₄₁ = f′²/4ϰ (α₁₂² +
α₂₄²) = 0, c) (1/i) t₄₁ = f′²/4ϰ (α₁₃² + α₃₄²) = 0, d) (1/i) t₂₂ = f′²/4ϰ α₂₂² = 1/4ϰ (∂γ′₂₂/∂t)², e) (1/i) t₂₃ =
f′²/4ϰ α₂₃² = 1/4ϰ (∂γ′₂₃/∂t)², f) (1/i) t₃₃ = f′²/4ϰ α₃₃² = 1/4ϰ (∂γ′₃₃/∂t)²", with t of (11), for ϰ ≠ 0 and f
differentiable at x₁ − t, every v: (a) for `typA v`, (1/i) t₄₁ = f′²/4ϰ (α₁₁² + α₁₄² + α₄₁² + α₄₄²) and that sum is 0,
the row as printed; counting the pair 14 once, α₁₁² + α₁₄² + α₄₄² = −v²; (b) for `typB v`, (1/i) t₄₁ = f′²/4ϰ
(α₁₂² + α₂₁² + α₂₄² + α₄₂²) = f′²/2ϰ (α₁₂² + α₂₄²), and α₁₂² + α₂₄² = 0, so the printed row holds, every member 0;
(c) likewise for `typC v` with 13, 34; (d) for `typD v`, (1/i) t₄₁ = f′²/4ϰ α₂₂² = 1/4ϰ (∂γ′₂₂/∂t)², while the printed
"(1/i) t₂₂ = f′²/4ϰ α₂₂²" holds exactly when f′v = 0; (e) for `typE v`, (1/i) t₄₁ = f′²/2ϰ α₂₃² = 1/2ϰ (∂γ′₂₃/∂t)²,
so "(1/i) t₄₁ = f′²/4ϰ α₂₃²" holds exactly when f′v = 0, and the printed "(1/i) t₂₃ = f′²/4ϰ α₂₃²" exactly when
f′v = 0; (f) for `typF v` as (d) with 33. -/
def EqRows693 : Prop :=
  ∀ (κ : ℝ) (f : ℝ → ℝ) (y : Pt), κ ≠ 0 → DifferentiableAt ℝ f (y 0 - y 3) → ∀ v : ℂ,
    (t11x (wave14 (typA v) f) κ 3 0 y / Complex.I
        = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ))
          * (typA v 0 0 ^ 2 + typA v 0 3 ^ 2 + typA v 3 0 ^ 2 + typA v 3 3 ^ 2)
      ∧ typA v 0 0 ^ 2 + typA v 0 3 ^ 2 + typA v 3 0 ^ 2 + typA v 3 3 ^ 2 = 0
      ∧ typA v 0 0 ^ 2 + typA v 0 3 ^ 2 + typA v 3 3 ^ 2 = -v ^ 2)
    ∧ (t11x (wave14 (typB v) f) κ 3 0 y / Complex.I
        = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ))
          * (typB v 0 1 ^ 2 + typB v 1 0 ^ 2 + typB v 1 3 ^ 2 + typB v 3 1 ^ 2)
      ∧ t11x (wave14 (typB v) f) κ 3 0 y / Complex.I
        = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (2 * (κ : ℂ)) * (typB v 0 1 ^ 2 + typB v 1 3 ^ 2)
      ∧ typB v 0 1 ^ 2 + typB v 1 3 ^ 2 = 0
      ∧ t11x (wave14 (typB v) f) κ 3 0 y / Complex.I
        = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ)) * (typB v 0 1 ^ 2 + typB v 1 3 ^ 2))
    ∧ (t11x (wave14 (typC v) f) κ 3 0 y / Complex.I
        = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ))
          * (typC v 0 2 ^ 2 + typC v 2 0 ^ 2 + typC v 2 3 ^ 2 + typC v 3 2 ^ 2)
      ∧ t11x (wave14 (typC v) f) κ 3 0 y / Complex.I
        = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (2 * (κ : ℂ)) * (typC v 0 2 ^ 2 + typC v 2 3 ^ 2)
      ∧ typC v 0 2 ^ 2 + typC v 2 3 ^ 2 = 0
      ∧ t11x (wave14 (typC v) f) κ 3 0 y / Complex.I
        = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ)) * (typC v 0 2 ^ 2 + typC v 2 3 ^ 2))
    ∧ (t11x (wave14 (typD v) f) κ 3 0 y / Complex.I
        = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ)) * typD v 1 1 ^ 2
      ∧ t11x (wave14 (typD v) f) κ 3 0 y / Complex.I
        = 1 / (4 * (κ : ℂ)) * pdc (fun z => wave14 (typD v) f z 1 1) 3 y ^ 2
      ∧ (t11x (wave14 (typD v) f) κ 1 1 y / Complex.I
          = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ)) * typD v 1 1 ^ 2
        ↔ ((deriv f (y 0 - y 3) : ℝ) : ℂ) * v = 0))
    ∧ (t11x (wave14 (typE v) f) κ 3 0 y / Complex.I
        = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (2 * (κ : ℂ)) * typE v 1 2 ^ 2
      ∧ t11x (wave14 (typE v) f) κ 3 0 y / Complex.I
        = 1 / (2 * (κ : ℂ)) * pdc (fun z => wave14 (typE v) f z 1 2) 3 y ^ 2
      ∧ (t11x (wave14 (typE v) f) κ 3 0 y / Complex.I
          = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ)) * typE v 1 2 ^ 2
        ↔ ((deriv f (y 0 - y 3) : ℝ) : ℂ) * v = 0)
      ∧ (t11x (wave14 (typE v) f) κ 1 2 y / Complex.I
          = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ)) * typE v 1 2 ^ 2
        ↔ ((deriv f (y 0 - y 3) : ℝ) : ℂ) * v = 0))
    ∧ (t11x (wave14 (typF v) f) κ 3 0 y / Complex.I
        = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ)) * typF v 2 2 ^ 2
      ∧ t11x (wave14 (typF v) f) κ 3 0 y / Complex.I
        = 1 / (4 * (κ : ℂ)) * pdc (fun z => wave14 (typF v) f z 2 2) 3 y ^ 2
      ∧ (t11x (wave14 (typF v) f) κ 2 2 y / Complex.I
          = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ)) * typF v 2 2 ^ 2
        ↔ ((deriv f (y 0 - y 3) : ℝ) : ℂ) * v = 0))

/-- p. 693, (18), "Es ergibt sich also, daß nur die Wellen des letzten Typs Energie transportieren, und zwar ist der
Energietransport einer beliebigen ebenen Welle gegeben durch I_x = (1/i) t₄₁ = 1/4ϰ [(∂γ′₂₂/∂t)² + 2(∂γ′₂₃/∂t)² +
(∂γ′₃₃/∂t)²]", with t of (11), for f differentiable at x₁ − t: (i) for α symmetric with (16), (1/i) t₄₁ is the right
side of (18), and it is f′²/4ϰ (α₂₂² + 2α₂₃² + α₃₃²); (ii) the superposition of the six types carries the current of
its parts of types d, e, f: those of types a–c contribute nothing and no product of two types appears; (iii) "nur die
Wellen des letzten Typs": for ϰ > 0, f′ ≠ 0 and α₂₂, α₂₃, α₃₃ real, (1/i) t₄₁ is real and ≥ 0, and it is 0 only when
α₂₂ = α₂₃ = α₃₃ = 0, that is when the wave has no part of types d, e, f; (iv) over ℂ the last clause fails:
α₂₂ = 1, α₃₃ = i (`typD 1 + typF i`) gives t₄₁ = 0. -/
def Eq18 : Prop :=
  (∀ (κ : ℝ) (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt), αᵀ = α → (∀ μ : Fin 4, rows16 α μ = 0) →
    DifferentiableAt ℝ f (y 0 - y 3) →
    t11x (wave14 α f) κ 3 0 y / Complex.I = rhs18 (wave14 α f) κ y
    ∧ t11x (wave14 α f) κ 3 0 y / Complex.I
      = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ)) * (α 1 1 ^ 2 + 2 * α 1 2 ^ 2 + α 2 2 ^ 2))
  ∧ (∀ (κ : ℝ) (u : Fin 6 → ℂ) (f : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ f (y 0 - y 3) →
      t11x (wave14 (sum17 u) f) κ 3 0 y = t11x (wave14 (typD (u 3) + typE (u 4) + typF (u 5)) f) κ 3 0 y)
  ∧ (∀ (κ : ℝ) (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt), 0 < κ → αᵀ = α →
      (∀ μ : Fin 4, rows16 α μ = 0) → (α 1 1).im = 0 → (α 1 2).im = 0 → (α 2 2).im = 0 →
      DifferentiableAt ℝ f (y 0 - y 3) → deriv f (y 0 - y 3) ≠ 0 →
      (t11x (wave14 α f) κ 3 0 y / Complex.I).im = 0 ∧ 0 ≤ (t11x (wave14 α f) κ 3 0 y / Complex.I).re
      ∧ (t11x (wave14 α f) κ 3 0 y = 0 → α 1 1 = 0 ∧ α 1 2 = 0 ∧ α 2 2 = 0))
  ∧ ∀ (κ : ℝ) (f : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ f (y 0 - y 3) →
      t11x (wave14 (typD 1 + typF Complex.I) f) κ 3 0 y = 0

/-- (18) against t_μσ of (9) of 1918, the energy components with the error of 1916 corrected (leg 40), for f
differentiable at x₁ − t: (i) for ϰ ≠ 0 and α symmetric with (16), (1/i) t₄₁ of (9) is the right side of (18) less 1/8ϰ
(∂(γ′₂₂ + γ′₃₃)/∂t)², that is 1/8ϰ [(∂(γ′₂₂ − γ′₃₃)/∂t)² + 4(∂γ′₂₃/∂t)²], and (18) is (1/i) t₄₁ of (9) exactly when
f′(α₂₂ + α₃₃) = 0; (ii) for a wave of type d alone, (18) is twice (1/i) t₄₁ of (9); (iii) for every complex λ the array
(20) of 1918 as repaired in leg 41 (`gp20`), (3) of the coordinate wave (19) of flat space (leg 41's `Eq20` (i), `Eq21`
(iii)), is symmetric and satisfies (16), every t_μσ of (9) of its wave (15) is 0, and (1/i) t₄₁ of (11) is f′²(λ₁ +
iλ₄)²/2ϰ; (iv) for the wave of types d and f with α₂₂ = α₃₃ = 1, a wave of the last type, every t_μσ of (9) is 0 and
(1/i) t₄₁ of (11) is f′²/2ϰ. -/
def EqErr693 : Prop :=
  (∀ (κ : ℝ) (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt), κ ≠ 0 → αᵀ = α →
    (∀ μ : Fin 4, rows16 α μ = 0) → DifferentiableAt ℝ f (y 0 - y 3) →
    t9x (wave14 α f) κ 3 0 y / Complex.I
      = rhs18 (wave14 α f) κ y
        - 1 / (8 * (κ : ℂ)) * (pdc (fun z => wave14 α f z 1 1) 3 y + pdc (fun z => wave14 α f z 2 2) 3 y) ^ 2
    ∧ t9x (wave14 α f) κ 3 0 y / Complex.I
      = 1 / (8 * (κ : ℂ)) * ((pdc (fun z => wave14 α f z 1 1) 3 y - pdc (fun z => wave14 α f z 2 2) 3 y) ^ 2
          + 4 * pdc (fun z => wave14 α f z 1 2) 3 y ^ 2)
    ∧ (t9x (wave14 α f) κ 3 0 y / Complex.I = rhs18 (wave14 α f) κ y
        ↔ ((deriv f (y 0 - y 3) : ℝ) : ℂ) * (α 1 1 + α 2 2) = 0))
  ∧ (∀ (κ : ℝ) (v : ℂ) (f : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ f (y 0 - y 3) →
      rhs18 (wave14 (typD v) f) κ y = 2 * (t9x (wave14 (typD v) f) κ 3 0 y / Complex.I))
  ∧ (∀ (κ : ℝ) (l : Fin 4 → ℂ) (f : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ f (y 0 - y 3) →
      (gp20 l)ᵀ = gp20 l ∧ (∀ μ : Fin 4, rows16 (gp20 l) μ = 0)
      ∧ (∀ μ σ : Fin 4, t9x (wave14 (gp20 l) f) κ μ σ y = 0)
      ∧ t11x (wave14 (gp20 l) f) κ 3 0 y / Complex.I
        = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 * (l 0 + Complex.I * l 3) ^ 2 / (2 * (κ : ℂ)))
  ∧ ∀ (κ : ℝ) (f : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ f (y 0 - y 3) →
      (∀ μ σ : Fin 4, t9x (wave14 (typD 1 + typF 1) f) κ μ σ y = 0)
      ∧ t11x (wave14 (typD 1 + typF 1) f) κ 3 0 y / Complex.I
        = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (2 * (κ : ℂ))

end Einstein1916.Naeherung
