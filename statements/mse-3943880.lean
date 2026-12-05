import Mathlib

/-!
# Ways to choose p < q from the odd numbers 1, 3, ..., 399

The question asks for the number of ways to choose `p, q` from `{1, 3, 5, ..., 399}` with `q > p`.
Formalized here: the set `M = {2i + 1 : i < 200}` has `19900` pairs `(p, q) ∈ M × M` with `p < q`.

Source: https://math.stackexchange.com/questions/3943880
-/

namespace OMA.S_mse_3943880

theorem main : ((((Finset.range 200).image (fun i : ℕ => 2 * i + 1)) ×ˢ ((Finset.range 200).image (fun i : ℕ => 2 * i + 1))).filter (fun x : ℕ × ℕ => x.1 < x.2)).card = 19900 := by
  sorry

end OMA.S_mse_3943880
