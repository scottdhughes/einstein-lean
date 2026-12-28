import EinsteinFormal.Brownsche1905.Defs65
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Statements: the osmotic pressure from the molecular theory of heat (1905), leg 65d

A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten
suspendierten Teilchen*, Annalen der Physik **17** (1905), 549–560. Each statement is a `Prop`, proved in `Proofs65d`:

* `EqEqualCells1905`: § 2 (p. 553), equal probabilities for two systems of cells that differ only in position, one cell for each particle, if the
  positions of the particles are independent and uniformly distributed. The converse is unprinted.
* `EqOsmotic1905`: § 2 (pp. 551–553), the free energy, `B = J V*ⁿ`, and the osmotic pressure `p = (RT/V*)(n/N) = (RT/N)ν`.
* `EqOsmoticWall1905`: unprinted. The factor `J` and the pressure if the energy may depend on the position of the wall.

The state of the system is `q = (p₁, …, p_l)`. The "unendlich kleinen parallelepipedförmigen Gebiete" of p. 552 are finite cells here,
with edges below some bound `δ > 0`; no limit is taken. The print says two things of the factor `J` in `dB = dx₁dy₁ … dz_n · J`. That `J` does
not depend on `V*`, "d. h. von der Lage der semipermeabeln Wand", is said on p. 552 with the form of `dB`; that it is the same for two
systems of regions in the same `V*` is shown on p. 553, from the equal probabilities. In `EqOsmotic1905` the wall changes the region of
integration and nothing else (p. 552: "es werden hierdurch die Integrationsgrenzen … beeinflußt"), so that `dB` for given cells does not depend
on it; and the volumes `V*` lie one inside the other. `EqOsmoticWall1905` keeps the second of these and drops the first.

Not derived here: the expression for `S` (p. 551) and the probability `dB/B` (p. 553), hypotheses here, which the print takes from the papers of
1902 and 1903, with the equations `∂p_ν/∂t = φ_ν`, `Σ ∂φ_ν/∂p_ν = 0` (p. 551); that independent motions, a homogeneous liquid and the absence of
forces lead to independent and uniformly distributed positions; the approximation ("mit genügender Annäherung", p. 553; the total volume of the
particles "klein gegen V*", p. 552): the statements suppose the equality exactly. -/

namespace Einstein1905.Brownsche

open MeasureTheory ProbabilityTheory

/-- § 2 (p. 552): a region `dx dy dz` for a centre of gravity, the parallelepiped with the corner `a` and the edges `d`
(`a j ≤ x j < a j + d j`). -/
def cell (a d : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ j, a j ≤ x j ∧ x j < a j + d j}

/-- § 2 (pp. 551–552): the integral `∫ e^{−EN/(RT)} dp₁ … dp_l` over the states in `G` for which the centre of gravity `X i` of the `i`-th
particle lies in `C i`, for each `i`. `G` stands for the conditions of the problem other than the wall. With `C i = V*` for every `i` this is
`B`, with `C i` the cells of p. 552 it is `dB`. -/
noncomputable def stateIntegral {l n : ℕ} (R T N : ℝ) (G : Set (Fin l → ℝ)) (E : (Fin l → ℝ) → ℝ)
    (X : Fin n → (Fin l → ℝ) → EuclideanSpace ℝ (Fin 3)) (C : Fin n → Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ∫ q in {q | q ∈ G ∧ ∀ i, X i q ∈ C i}, Real.exp (-(E q * N / (R * T)))

/-- § 2 (p. 551): the free energy `F = −(RT/N) lg B`. -/
noncomputable def freeEnergy (R T N B : ℝ) : ℝ := -(R * T / N) * Real.log B

/-- § 2 (p. 553): `dB/B = dB′/B` for any two systems of cells in `V` (the `V*` of the print), one cell for each particle, that differ only in
position ("nur durch ihre Lage, nicht aber durch ihre Größe", p. 552), the edges being less than some `δ > 0`. -/
def EqualCells {l n : ℕ} (R T N : ℝ) (G : Set (Fin l → ℝ)) (E : (Fin l → ℝ) → ℝ)
    (X : Fin n → (Fin l → ℝ) → EuclideanSpace ℝ (Fin 3)) (V : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ δ > 0, ∀ a a' d : Fin n → Fin 3 → ℝ, (∀ i j, 0 < d i j ∧ d i j < δ) →
    (∀ i, cell (a i) (d i) ⊆ V ∧ cell (a' i) (d i) ⊆ V) →
    stateIntegral R T N G E X (fun i => cell (a i) (d i)) / stateIntegral R T N G E X (fun _ => V) =
      stateIntegral R T N G E X (fun i => cell (a' i) (d i)) / stateIntegral R T N G E X (fun _ => V)

/-- The conditions on one position of the wall: `V*` is open; `G`, the energy and the centres of gravity are measurable; `B` is finite and not
zero; and the probabilities of equal cells are equal (`EqualCells`). -/
def WallPosition {l n : ℕ} (R T N : ℝ) (G : Set (Fin l → ℝ)) (E : (Fin l → ℝ) → ℝ)
    (X : Fin n → (Fin l → ℝ) → EuclideanSpace ℝ (Fin 3)) (V : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsOpen V ∧ MeasurableSet G ∧ Measurable E ∧ (∀ i, Measurable (X i)) ∧
    IntegrableOn (fun q => Real.exp (-(E q * N / (R * T)))) {q | q ∈ G ∧ ∀ i, X i q ∈ V} ∧
    0 < stateIntegral R T N G E X (fun _ => V) ∧ EqualCells R T N G E X V

/-- § 2 (p. 553). `P` is the probability of the states: for a set of states, the integral over those of them that count in `B`, divided by `B`;
the print has this for `dB`, from the paper of 1903. "Sind nun die Bewegungen der einzelnen Teilchen (mit genügender Annäherung) voneinander
unabhängig, ist die Flüssigkeit homogen und wirken auf die Teilchen keine Kräfte, so müssen bei gleicher Größe der Gebiete die den beiden
Gebietssystemen zukommenden Wahrscheinlichkeiten einander gleich sein." Here: if the positions of the particles are independent and each is
uniformly distributed over `V*`, open and of finite volume, `EqualCells` holds. The converse is unprinted: `EqualCells` gives independent,
uniformly distributed positions. -/
def EqEqualCells1905 : Prop :=
  ∀ (l n : ℕ) (R T N : ℝ) (G : Set (Fin l → ℝ)) (E : (Fin l → ℝ) → ℝ) (X : Fin n → (Fin l → ℝ) → EuclideanSpace ℝ (Fin 3))
      (V : Set (EuclideanSpace ℝ (Fin 3))) (P : Measure (Fin l → ℝ)) [IsProbabilityMeasure P],
    0 < R → 0 < T → 0 < N → IsOpen V → volume V ≠ ⊤ → MeasurableSet G → Measurable E → (∀ i, Measurable (X i)) →
    IntegrableOn (fun q => Real.exp (-(E q * N / (R * T)))) {q | q ∈ G ∧ ∀ i, X i q ∈ V} →
    0 < stateIntegral R T N G E X (fun _ => V) →
    (∀ A, MeasurableSet A → P.real A =
      (∫ q in A ∩ {q | q ∈ G ∧ ∀ i, X i q ∈ V}, Real.exp (-(E q * N / (R * T)))) / stateIntegral R T N G E X (fun _ => V)) →
    (EqualCells R T N G E X V ↔ iIndepFun X P ∧ ∀ i, P.map (X i) = volume[|V])

/-- § 2 (pp. 551–553). First part: with `S = Ē/T + 2ϰ lg ∫ e^{−E/(2ϰT)} dp₁ … dp_l` and `2ϰN = R`, `Ē − TS` is the printed
`F = −(R/N) T lg ∫ e^{−EN/(RT)} dp₁ … dp_l` (the print says "daher" and does not write `Ē − TS`; `U` is `Ē`). This is algebra; it speaks of a free
energy only if the integral is finite and not 0.

Second part: `V w` is the partial volume `V*` when its size is `w`, for `v₁ < w < v₂`. It grows with `w`, so the wall is moved outward. The state
variables, the energy and the conditions `G` do not depend on the wall. For each `w`, `EqualCells` holds in `V w`. Then there is one number
`J > 0` for all these `w` ("weder von V* noch von x₁, y₁ … z_n abhängig") with `dB = dx₁dy₁ … dz_n · J`, here for any measurable regions `C i` in
`V w`, with the product of their volumes for `dx₁dy₁ … dz_n`; `B = J V*ⁿ`; `F = −(RT/N){lg J + n lg V*}`; and
`p = −∂F/∂V* = (RT/V*)(n/N) = (RT/N)ν` with `ν = n/V*`, the osmotic pressure of § 1. The number `n` is the only property of the particles in it.
-/
def EqOsmotic1905 : Prop :=
  (∀ (l : ℕ) (D : Set (Fin l → ℝ)) (E : (Fin l → ℝ) → ℝ) (R T N κ U S : ℝ), 0 < R → 0 < T → 0 < N → 2 * κ * N = R →
    S = U / T + 2 * κ * Real.log (∫ q in D, Real.exp (-(E q / (2 * κ * T)))) →
    U - T * S = -(R / N) * T * Real.log (∫ q in D, Real.exp (-(E q * N / (R * T)))) ∧
    U - T * S = freeEnergy R T N (∫ q in D, Real.exp (-(E q * N / (R * T))))) ∧
  ∀ (l n : ℕ) (R T N v₁ v₂ : ℝ) (G : Set (Fin l → ℝ)) (E : (Fin l → ℝ) → ℝ)
      (X : Fin n → (Fin l → ℝ) → EuclideanSpace ℝ (Fin 3)) (V : ℝ → Set (EuclideanSpace ℝ (Fin 3))),
    0 < R → 0 < T → 0 < N → 0 ≤ v₁ → v₁ < v₂ →
    (∀ w ∈ Set.Ioo v₁ v₂, volume (V w) = ENNReal.ofReal w ∧ WallPosition R T N G E X (V w)) →
    (∀ w ∈ Set.Ioo v₁ v₂, ∀ w' ∈ Set.Ioo v₁ v₂, w ≤ w' → V w ⊆ V w') →
    ∃ J > 0, ∀ w ∈ Set.Ioo v₁ v₂,
      (∀ C : Fin n → Set (EuclideanSpace ℝ (Fin 3)), (∀ i, MeasurableSet (C i) ∧ C i ⊆ V w) →
        stateIntegral R T N G E X C = (∏ i, volume.real (C i)) * J) ∧
      stateIntegral R T N G E X (fun _ => V w) = J * w ^ n ∧
      freeEnergy R T N (stateIntegral R T N G E X (fun _ => V w)) = -(R * T / N) * (Real.log J + n * Real.log w) ∧
      -deriv (fun u => freeEnergy R T N (stateIntegral R T N G E X (fun _ => V u))) w = R * T / w * (n / N) ∧
      R * T / w * (n / N) = osmoticPressure R T N (n / w)

/-- Unprinted. Here the conditions `G w` and the energy `E w` may depend on the position of the wall, given by the size `w` of `V*`,
`v₁ < w < v₂`. For each `w`, `EqualCells` holds in `V w`, and `V w` grows with `w`. Write `B(w) = J(w) wⁿ`. Then:

* `dB = dx₁dy₁ … dz_n · J(w)`, here for any measurable regions `C i` in `V w` and the product of their volumes: for each position of the wall `J`
  is the same for all of them.
* Where `J` has a derivative, `−∂F/∂V* = (RT/N)(n/w + J′(w)/J(w))`. This is the osmotic pressure of § 1 if and only if `J′(w) = 0`.
* The following are equivalent: the integral `dB` over cells that lie in both `V w` and `V w′` is the same for both positions of the wall, for
  all `w`, `w′`; `J` is constant; `J` has a derivative and `−∂F/∂V*` is the osmotic pressure of § 1 for every `w`.

So the equal probabilities at each position of the wall do not give the pressure by themselves; `wall_energy` of `Proofs65d` is an example. -/
def EqOsmoticWall1905 : Prop :=
  ∀ (l n : ℕ) (R T N v₁ v₂ : ℝ) (G : ℝ → Set (Fin l → ℝ)) (E : ℝ → (Fin l → ℝ) → ℝ)
      (X : Fin n → (Fin l → ℝ) → EuclideanSpace ℝ (Fin 3)) (V : ℝ → Set (EuclideanSpace ℝ (Fin 3))) (J : ℝ → ℝ),
    0 < R → 0 < T → 0 < N → 0 ≤ v₁ → v₁ < v₂ →
    (∀ w ∈ Set.Ioo v₁ v₂, volume (V w) = ENNReal.ofReal w ∧ WallPosition R T N (G w) (E w) X (V w)) →
    (∀ w ∈ Set.Ioo v₁ v₂, ∀ w' ∈ Set.Ioo v₁ v₂, w ≤ w' → V w ⊆ V w') →
    (∀ w ∈ Set.Ioo v₁ v₂, stateIntegral R T N (G w) (E w) X (fun _ => V w) = J w * w ^ n) →
    (∀ w ∈ Set.Ioo v₁ v₂, ∀ C : Fin n → Set (EuclideanSpace ℝ (Fin 3)), (∀ i, MeasurableSet (C i) ∧ C i ⊆ V w) →
      stateIntegral R T N (G w) (E w) X C = (∏ i, volume.real (C i)) * J w) ∧
    (∀ w ∈ Set.Ioo v₁ v₂, DifferentiableAt ℝ J w →
      -deriv (fun u => freeEnergy R T N (stateIntegral R T N (G u) (E u) X (fun _ => V u))) w =
        R * T / N * (n / w + deriv J w / J w) ∧
      (-deriv (fun u => freeEnergy R T N (stateIntegral R T N (G u) (E u) X (fun _ => V u))) w =
        osmoticPressure R T N (n / w) ↔ deriv J w = 0)) ∧
    ((∀ w ∈ Set.Ioo v₁ v₂, ∀ w' ∈ Set.Ioo v₁ v₂, ∀ a d : Fin n → Fin 3 → ℝ, (∀ i j, 0 < d i j) →
        (∀ i, cell (a i) (d i) ⊆ V w ∩ V w') →
        stateIntegral R T N (G w) (E w) X (fun i => cell (a i) (d i)) =
          stateIntegral R T N (G w') (E w') X (fun i => cell (a i) (d i))) ↔
      ∀ w ∈ Set.Ioo v₁ v₂, ∀ w' ∈ Set.Ioo v₁ v₂, J w = J w') ∧
    ((∀ w ∈ Set.Ioo v₁ v₂, ∀ w' ∈ Set.Ioo v₁ v₂, J w = J w') ↔
      ∀ w ∈ Set.Ioo v₁ v₂, DifferentiableAt ℝ J w ∧
        -deriv (fun u => freeEnergy R T N (stateIntegral R T N (G u) (E u) X (fun _ => V u))) w = osmoticPressure R T N (n / w))

end Einstein1905.Brownsche
