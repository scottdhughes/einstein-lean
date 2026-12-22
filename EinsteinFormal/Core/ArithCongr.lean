import Mathlib

/-!
# `arith_congr`

One step of congruence for an equation between two sums, differences, products, quotients or negatives. The two sides
are matched on their outermost operation only; an argument that is the same on both sides is closed by `rfl` at reducible
transparency, so real-number expressions are not unfolded. Any other goal goes to `congr 1`.
-/

/-- `arith_congr` splits `a ∘ b = c ∘ d` into `a = c` and `b = d` for `∘` among `+ - * /`, and `-a = -c` into `a = c`;
arguments that agree are closed. Otherwise it is `congr 1`. -/
macro "arith_congr" : tactic => `(tactic| first
  | (with_reducible_and_instances refine congrArg₂ (@HSub.hSub _ _ _ _) ?_ ?_) <;> try with_reducible rfl
  | (with_reducible_and_instances refine congrArg₂ (@HAdd.hAdd _ _ _ _) ?_ ?_) <;> try with_reducible rfl
  | (with_reducible_and_instances refine congrArg₂ (@HMul.hMul _ _ _ _) ?_ ?_) <;> try with_reducible rfl
  | (with_reducible_and_instances refine congrArg₂ (@HDiv.hDiv _ _ _ _) ?_ ?_) <;> try with_reducible rfl
  | (with_reducible_and_instances refine congrArg (@Neg.neg _ _) ?_) <;> try with_reducible rfl
  | congr 1)
