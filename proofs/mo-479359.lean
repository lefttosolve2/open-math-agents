import OMAStatements.S_mo_479359
import Mathlib

-- Problem: mo-479359
-- Upstream: https://mathoverflow.net/questions/479359
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_479359

namespace OMA.Aux_mo_479359

lemma transport {M : Nat → Type} (A : GrAb M) (F : Nat → ∀ n, M n → Prop)
    (p : Nat) {i j : Nat} (e : i = j) (x y : M i)
    (h : F p i (A.add x (A.neg y))) :
    F p j (A.add (e ▸ x) (A.neg (e ▸ y))) := by
  cases e
  exact h

lemma survives {R : Nat → Type} {gR : GrRing R} {E : Nat → Nat → Nat → Type}
    (S : SpecSeqData R gR E) (n : Nat) (b : E 2 0 n)
    (van : ∀ r p (x : E r p n), 2 ≤ r → S.imD r p n x → x = (S.ab r p n).zero 0)
    (hb : b ≠ (S.ab 2 0 n).zero 0) (r : Nat) (hr : 2 ≤ r)
    (k : Nat) (c : R k) (hc : c ≠ gR.ab.zero k) :
    S.smul c (S.proj r 0 n b) ≠ (S.ab r (k + 0) n).zero 0 := by
  rw [← S.proj_smul]
  induction hr with
  | refl =>
    rw [S.proj_two]
    exact S.e2_free k n c b hc hb
  | step hr ih =>
    rename_i r
    intro h
    exact ih (((S.proj_succ_zero_iff r _ _ _ hr).mp h).elim id (van r _ _ hr))

end OMA.Aux_mo_479359

open OMA.Aux_mo_479359

theorem OMA.solution : type_of% @OMA.S_mo_479359.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R M gR gM F h
    have down : ∀ i j n (x : M n), i ≤ j → F j n x → F i n x := by
      intro i j n x hij
      induction hij with
      | refl => exact id
      | step _ ih => exact fun hx => ih (h.desc _ n hx)
    refine ⟨?_, fun _ _ => h.zero_mem _ _, fun _ _ _ _ => h.add_mem _ _, ?_, ?_, ?_, ?_⟩
    · intro q n x hx
      exact down (n - (q + 1)) (n - q) n x (by omega) hx
    · intro q k n r x hx
      exact down (k + n - q) (k + (n - q)) _ _ (by omega) (h.mult k _ n r hx)
    · intro p q x
      unfold rowFilt
      constructor
      · rw [Nat.add_sub_cancel]
      · intro hq
        rw [show p + q - (q - 1) = p + 1 by omega]
    · intro k p q r x y hxy
      have hm := h.mult k (p + 1) (p + q) r hxy
      rw [gM.smul_add, gM.smul_neg] at hm
      exact transport gM.ab F (k + p + 1) (Nat.add_assoc k p q).symm _ _ hm
    · intro n a ha k r hr he
      apply ha k r hr
      rw [he]
      exact h.zero_mem _ _
  · intro R H B gR gH gB piStar iStar mul kill
    have hz : ∀ {k n} (r : R k) (a : H n), 1 ≤ k →
        iStar (gH.mul (piStar r) a) = gB.ab.zero (k + n) := by
      intro k n r a hk
      rw [mul, kill r hk, gB.zero_mul]
    refine ⟨@hz, ?_⟩
    intro g k n r a hk hn lin
    exact hn ((lin r a).symm.trans (hz r a hk))
  · intro R gR E S
    refine ⟨?_, survives S⟩
    intro n b top
    apply survives S n b
    intro r p x hr
    exact S.imD_vanish_of_row_zero r p n x hr
      (S.row_zero_prop r _ hr (top _ (by omega)))
  · refine ⟨?_, fun _ _ => rfl, ?_, fun _ _ => rfl, ?_, ⟨rfl, rfl, ?_⟩, ?_⟩
    · intro h
      have he : (1 : Int) = 0 := congrArg PolyT.val h
      omega
    · intro k n r x
      change borelD (k + n) (borelMod.smul r x) = borelMod.smul r (borelD n x)
      simp [borelD, borelMod]
    · intro n r hr h
      cases n with
      | zero => exact h
      | succ n =>
        obtain ⟨y, hy⟩ := h
        have he : 0 = r.val := congrArg BorelCochain.c0 hy
        apply hr
        cases r
        simp [polyTRing, polyTAb] at he ⊢
        exact he.symm
    · rintro ⟨y, hy⟩
      have he : y.c3 = 1 := congrArg BorelCochain.c2 hy
      have hz := y.hc3 (Or.inr (by decide))
      omega
    · exact ⟨⟨0, 0, 1, fun _ => rfl, fun _ => rfl, fun h => by simp at h⟩, rfl⟩
