import OMAStatements.S_mo_479359
import Mathlib

/-!
Every part is elementary. Part 1 re-indexes the filtration and uses the descending
property; Part 2 uses multiplicativity of the fibre restriction; Part 3 is an induction on
the page number using the axioms of the spectral sequence data; Part 4 is a direct
computation in the explicit Borel cochain complex.
-/

open OMA.S_mo_479359 in
theorem OMA.solution : type_of% @OMA.S_mo_479359.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R M gR gM F hF
    have hdesc : ∀ n (x : M n) (d p : ℕ), F (p + d) n x → F p n x := by
      intro n x d
      induction d with
      | zero => intro p h; exact h
      | succ d ih => intro p h; exact ih p (hF.desc (p + d) n h)
    have hle : ∀ n (x : M n) (p p' : ℕ), p' ≤ p → F p n x → F p' n x := by
      intro n x p p' hp h
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
      exact hdesc n x d p' h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q n x h
      exact hle n x (n - q) (n - (q + 1)) (by omega) h
    · intro q n
      exact hF.zero_mem _ _
    · intro q n x y hx hy
      exact hF.add_mem _ _ hx hy
    · intro q k n r x h
      have h1 := hF.mult k (n - q) n r h
      exact hle (k + n) _ (k + (n - q)) (k + n - q) (by omega) h1
    · intro p q x
      constructor
      · show F (p + q - q) (p + q) x ↔ F p (p + q) x
        rw [Nat.add_sub_cancel]
      · intro hq
        show F (p + q - (q - 1)) (p + q) x ↔ F (p + 1) (p + q) x
        rw [show p + q - (q - 1) = p + 1 by omega]
    · intro k p q r x y hxy
      have h1 := hF.mult k (p + 1) (p + q) r hxy
      rw [gM.smul_add, gM.smul_neg] at h1
      unfold GrEquiv
      generalize Nat.add_assoc k p q = e
      revert e
      generalize k + p + q = m
      intro e
      subst e
      exact h1
    · intro n a ha k r hr h0
      apply ha k r hr
      rw [h0]
      exact hF.zero_mem _ _
  · intro R H B gR gH gB piStar iStar hmul hpi
    have h1 : ∀ {k n} (r : R k) (a : H n), 1 ≤ k →
        iStar (gH.mul (piStar r) a) = gB.ab.zero (k + n) := by
      intro k n r a hk
      rw [hmul, hpi r hk, gB.zero_mul]
    refine ⟨h1, ?_⟩
    intro gBMod k n r a hk hne hlin
    exact hne ((hlin r a).symm.trans (h1 r a hk))
  · intro R gR E S
    have key : ∀ (n : ℕ) (b : E 2 0 n),
        (∀ r p (x : E r p n), 2 ≤ r → S.imD r p n x → x = (S.ab r p n).zero 0) →
        b ≠ (S.ab 2 0 n).zero 0 →
        ∀ (r : ℕ), 2 ≤ r → ∀ (k : ℕ) (c : R k), c ≠ gR.ab.zero k →
          S.smul c (S.proj r 0 n b) ≠ (S.ab r (k + 0) n).zero 0 := by
      intro n b himD hb r hr k c hc
      induction r, hr using Nat.le_induction with
      | base =>
        rw [S.proj_two]
        exact S.e2_free k n c b hc hb
      | succ r hr ih =>
        intro h0
        rw [← S.proj_smul] at h0
        rw [← S.proj_smul] at ih
        rcases (S.proj_succ_zero_iff r (k + 0) n (S.smul c b) hr).mp h0 with h | h
        · exact ih h
        · exact ih (himD r _ _ hr h)
    refine ⟨?_, ?_⟩
    · intro n b htop hb
      refine key n b ?_ hb
      intro r p x hr hx
      refine S.imD_vanish_of_row_zero r p n x hr ?_ hx
      intro p' y
      exact S.row_zero_prop r (n + r - 1) hr (htop (n + r - 1) (by omega)) p' y
    · intro n b himD hb
      exact key n b himD hb
  · have hext : ∀ m (a b : BorelCochain m), a.c0 = b.c0 → a.c2 = b.c2 → a.c3 = b.c3 → a = b := by
      rintro m ⟨a0, a2, a3, _, _, _⟩ ⟨b0, b2, b3, _, _, _⟩ h0 h2 h3
      have e0 : a0 = b0 := h0
      have e2 : a2 = b2 := h2
      have e3 : a3 = b3 := h3
      subst e0 e2 e3
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro h
      have h1 := congrArg PolyT.val h
      exact absurd h1 (by decide)
    · intro n x
      rfl
    · intro k n r x
      show borelD (k + n) (borelMod.smul r x) = borelMod.smul r (borelD n x)
      apply hext
      · show (0 : ℤ) = r.val * 0
        exact (mul_zero _).symm
      · rfl
      · show (0 : ℤ) = r.val * 0
        exact (mul_zero _).symm
    · intro n r
      rfl
    · intro n r hr hcob
      rcases n with _ | m
      · exact (hcob : False).elim
      · obtain ⟨y, hy⟩ := hcob
        have h0 : r.val = 0 := (congrArg BorelCochain.c0 hy).symm
        apply hr
        rcases r with ⟨v, hv⟩
        have e : v = 0 := h0
        subst e
        rfl
    · rfl
    · rfl
    · intro hcob
      obtain ⟨y, hy⟩ := hcob
      have h2 : y.c3 = 1 := congrArg BorelCochain.c2 hy
      have h3 := y.hc3 (Or.inr (by norm_num))
      omega
    · show ∃ y : BorelCochain 3, borelD 3 y = _
      refine ⟨⟨0, 0, 1, fun _ => rfl, fun _ => rfl, fun h => absurd h (by decide)⟩, ?_⟩
      exact hext _ _ _ rfl rfl rfl
