import Mathlib

/-!
# Definitions for §§ 1–2 of *Zur Elektrodynamik bewegter Körper* (1905)

A. Einstein, Annalen der Physik 17 (1905), 891–921, § 1 (pp. 892–895, "Definition der Gleichzeitigkeit") and § 2 (pp.
895–897, "Über die Relativität von Längen und Zeiten"). Displays as printed (pp. 894–897).

Everything in §§ 1–2 happens along one line: the light goes from A to B and back, and the rod lies on the X axis. The X
axis is laid along that line, so a position is a real number and a point moving uniformly along it is `rayX`. The time t
is the time of the "resting" system K: a parameter in which, by principle 2 of p. 895, every light ray moves with the
velocity V, toward +x or −x, whatever the motion of its emitter. A clock at rest in K "von genau derselben
Beschaffenheit" as the clock at A runs at the same rate and reads the time t plus its own constant (`clock`); § 1's
definition of synchronism (`Synchronous`) is what fixes which constants count as synchronous. This leg uses no
transformation: the statements are about real numbers only. The layer of § 3 (`Defs12`) is used only by two further
theorems of `Proofs14`, which prove what § 2 promises for later.
-/

namespace Einstein1905.Elektrodynamik

/-- A point moving uniformly along the X axis of K: at x₀ at the time t₀, with the velocity c, it is at x₀ + c(t − t₀)
at the time t. A light ray toward +x has c = V, toward −x c = −V (p. 895, principle 2: "Jeder Lichtstrahl bewegt sich im
„ruhenden“ Koordinatensystem mit der bestimmten Geschwindigkeit V, unabhängig davon, ob dieser Lichtstrahl von einem
ruhenden oder bewegten Körper emittiert ist"); the ends of the moving rod have c = v (p. 895). -/
def rayX (x₀ t₀ c t : ℝ) : ℝ := x₀ + c * (t - t₀)

/-- The reading, at the time t of K, of a clock at rest in K with the constant a: t + a. Clocks "von genau derselben
Beschaffenheit" (p. 893) run at the same rate; the constant is what § 1's definition adjusts. -/
def clock (a t : ℝ) : ℝ := t + a

/-- p. 894: the clocks at A (constant a) and at B (constant b), at the distance d, are synchronous "wenn
t_B − t_A = t′_A − t_B", for a ray leaving A at any time s (t_A = `clock a s`), reflected at B
(t_B = `clock b (s + d/V)`) and back at A (t′_A = `clock a (s + 2d/V)`). The "∀ s" is harmless: `Eq894Sync` gives the
condition a = b for each s. -/
def Synchronous (V d a b : ℝ) : Prop :=
  ∀ s : ℝ, clock b (s + d / V) - clock a s = clock a (s + 2 * d / V) - clock b (s + d / V)

end Einstein1905.Elektrodynamik
