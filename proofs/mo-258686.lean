import OMAStatements.S_mo_258686
import Mathlib

/-!
In the countable product of circles every neighbourhood of the identity contains the points
`e_n` that are `-1` in coordinate `n` and `1` elsewhere, for all large `n` (they converge to the
identity in the product topology).  Then `e_n` and `1` are two distinct square roots of `1` in the
neighbourhood, so no neighbourhood of the identity is uniquely divisible.
-/

namespace OMA.S_mo_258686.Proof

open OMA.S_mo_258686

theorem neg_one_ne : (-1 : Circle) ≠ 1 := by
  intro h
  have := congrArg (fun c : Circle => (c : ℂ)) h
  simp at this
  norm_num at this

noncomputable def e (n : ℕ) : G := Function.update 1 n (-1)

theorem tendsto_e : Filter.Tendsto e Filter.atTop (nhds 1) := by
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_const_nhds.congr'
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨i + 1, fun n hn => ?_⟩
  have hne : i ≠ n := by omega
  simp [e, Function.update_of_ne hne]

theorem e_sq (n : ℕ) : e n ^ 2 = 1 := by
  funext i
  simp only [e, Pi.pow_apply, Pi.one_apply]
  by_cases h : i = n
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem e_ne (n : ℕ) : e n ≠ 1 := by
  intro h
  have := congrFun h n
  simp [e] at this
  exact neg_one_ne this

end OMA.S_mo_258686.Proof

open OMA.S_mo_258686 OMA.S_mo_258686.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_258686.main := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro hd
    have hc : PreconnectedSpace G := inferInstance
    exact e_ne 0 (hc.constant (Y := G) continuous_id)
  · rintro ⟨U, hU, h1, hdiv⟩
    have hev : ∀ᶠ n in Filter.atTop, e n ∈ U := tendsto_e (hU.mem_nhds h1)
    obtain ⟨n, hn⟩ := hev.exists
    obtain ⟨y, _, huniq⟩ := hdiv 1 h1 2 (by norm_num)
    have h1' := huniq 1 ⟨h1, one_pow 2⟩
    have h2' := huniq (e n) ⟨hn, e_sq n⟩
    exact e_ne n (h2'.trans h1'.symm)
