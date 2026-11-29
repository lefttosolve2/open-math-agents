import OMAStatements.S_mo_227785

namespace OMA.P_mo_227785

open Filter

abbrev R : Type := (cofinite : Filter ℕ).Germ (ZMod 2)

lemma zmod2_idem (x : ZMod 2) : x * x = x := by
  revert x; decide

lemma idem_of (h : ℕ → ZMod 2) : IsIdempotentElem ((h : R)) := by
  show ((h : R)) * h = h
  rw [← Filter.Germ.coe_mul]
  congr 1
  funext n
  exact zmod2_idem (h n)

lemma coe_ne_zero (h : ℕ → ZMod 2) (hS : {n | h n ≠ 0}.Infinite) : ((h : R)) ≠ 0 := by
  intro h0
  have : h =ᶠ[cofinite] (0 : ℕ → ZMod 2) := by
    rw [← Filter.Germ.coe_eq]
    exact h0
  rw [Filter.EventuallyEq, Filter.eventually_cofinite] at this
  exact hS (by simpa using this)

lemma split_infinite (S : Set ℕ) [DecidablePred (· ∈ S)] (hS : S.Infinite) (r : ℕ) (hr : r < 2) :
    {n | n ∈ S ∧ Nat.count (· ∈ S) n % 2 = r}.Infinite := by
  have hinj : Function.Injective (fun k : ℕ => Nat.nth (· ∈ S) (2 * k + r)) := by
    intro a b hab
    have := Nat.nth_injective hS hab
    omega
  refine Set.infinite_of_injective_forall_mem hinj ?_
  intro k
  refine ⟨Nat.nth_mem_of_infinite hS _, ?_⟩
  show Nat.count (· ∈ S) (Nat.nth (· ∈ S) (2 * k + r)) % 2 = r
  rw [Nat.count_nth_of_infinite (p := (· ∈ S)) hS]
  omega

lemma no_primitive (e : R) (he : IsIdempotentElem e) (hne : e ≠ 0)
    (hprim : ∀ f g : R, IsIdempotentElem f → IsIdempotentElem g → f * g = 0 → e = f + g →
      f = 0 ∨ g = 0) : False := by
  induction e using Filter.Germ.inductionOn with
  | h h =>
  classical
  let S : Set ℕ := {n | h n ≠ 0}
  have hS : S.Infinite := by
    intro hfin
    apply hne
    rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq, Filter.EventuallyEq, Filter.eventually_cofinite]
    simpa [S] using hfin
  let c : ℕ → ℕ := fun n => Nat.count (· ∈ S) n % 2
  let f : ℕ → ZMod 2 := fun n => if c n = 0 then h n else 0
  let g : ℕ → ZMod 2 := fun n => if c n = 0 then 0 else h n
  have hfg : f * g = 0 := by
    funext n
    simp only [f, g, Pi.mul_apply, Pi.zero_apply]
    split_ifs <;> simp
  have hsum : h = f + g := by
    funext n
    simp only [f, g, Pi.add_apply]
    split_ifs <;> simp
  rcases hprim f g (idem_of f) (idem_of g)
      (by rw [← Filter.Germ.coe_mul, hfg]; rfl)
      (by rw [← Filter.Germ.coe_add, ← hsum]) with h0 | h0
  · refine coe_ne_zero f ?_ h0
    refine (split_infinite S hS 0 (by norm_num)).mono ?_
    rintro n ⟨hn, hc⟩
    show (if Nat.count (· ∈ S) n % 2 = 0 then h n else 0) ≠ 0
    rw [if_pos hc]
    exact hn
  · refine coe_ne_zero g ?_ h0
    refine (split_infinite S hS 1 (by norm_num)).mono ?_
    rintro n ⟨hn, hc⟩
    show (if Nat.count (· ∈ S) n % 2 = 0 then 0 else h n) ≠ 0
    rw [if_neg (by omega)]
    exact hn

end OMA.P_mo_227785

theorem OMA.solution : type_of% @OMA.S_mo_227785.main := by
  intro H
  have h1 := H OMA.P_mo_227785.R 1 (fun e he hne hprim =>
    (OMA.P_mo_227785.no_primitive e he hne hprim).elim)
  exact one_ne_zero h1
