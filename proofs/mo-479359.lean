import OMAStatements.S_mo_479359

open OMA.S_mo_479359

namespace OMA.P_mo_479359

theorem filt_mono {R M : Nat → Type} {gR : GrRing R} {gM : GrMod gR M}
    {F : Nat → ∀ n, M n → Prop} (h : MultDescFilt gR gM F)
    {a b n : Nat} {x : M n} (hab : a ≤ b) (hx : F b n x) : F a n x := by
  induction b with
  | zero => simpa [show a = 0 by omega] using hx
  | succ b ih =>
    by_cases hle : a ≤ b
    · exact ih hle (h.desc b n hx)
    · simpa [show a = b + 1 by omega] using hx

theorem transport_filt {R M : Nat → Type} {gR : GrRing R} (gM : GrMod gR M)
    (F : Nat → ∀ n, M n → Prop) {a b : Nat} (e : a = b)
    (p : Nat) (x y : M a) (h : F p a (gM.ab.add x (gM.ab.neg y))) :
    F p b (gM.ab.add (e ▸ x) (gM.ab.neg (e ▸ y))) := by
  cases e
  exact h

theorem survives {R : Nat → Type} {gR : GrRing R} {E : Nat → Nat → Nat → Type}
    (S : SpecSeqData R gR E) {n : Nat} (b : E 2 0 n)
    (h : ∀ r p (x : E r p n), 2 ≤ r → S.imD r p n x → x = (S.ab r p n).zero 0)
    (hb : b ≠ (S.ab 2 0 n).zero 0)
    (r : Nat) (hr : 2 ≤ r) (k : Nat) (c : R k) (hc : c ≠ gR.ab.zero k) :
    S.smul c (S.proj r 0 n b) ≠ (S.ab r (k + 0) n).zero 0 := by
  rw [← S.proj_smul]
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr' : 2 ≤ r
    · intro hz
      rcases (S.proj_succ_zero_iff r (k + 0) n (S.smul c b) hr').mp hz with hz | hi
      · exact ih hr' hz
      · exact ih hr' (h r (k + 0) _ hr' hi)
    · have he : r + 1 = 2 := by omega
      change S.proj (r + 1) (k + 0) n (S.smul c b) ≠ _
      rw [he, S.proj_two]
      exact S.e2_free k n c b hc hb

theorem cochain_eq {n : Nat} {x y : BorelCochain n}
    (h0 : x.c0 = y.c0) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x
  cases y
  simp_all

theorem transport_cochain {a b : Nat} (e : a = b) (x : BorelCochain a) :
    (e ▸ x : BorelCochain b).c0 = x.c0 ∧
    (e ▸ x : BorelCochain b).c2 = x.c2 ∧
    (e ▸ x : BorelCochain b).c3 = x.c3 := by
  cases e
  exact ⟨rfl, rfl, rfl⟩

end OMA.P_mo_479359

open OMA.P_mo_479359

theorem OMA.solution : type_of% @OMA.S_mo_479359.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R M gR gM F h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q n x hx
      exact filt_mono h (by omega : n - (q + 1) ≤ n - q) hx
    · intro q n
      exact h.zero_mem (n - q) n
    · intro q n x y hx hy
      exact h.add_mem (n - q) n hx hy
    · intro q k n r x hx
      exact filt_mono h (by omega : k + n - q ≤ k + (n - q)) (h.mult k (n - q) n r hx)
    · intro p q x
      unfold rowFilt
      constructor
      · rw [show p + q - q = p by omega]
      · intro hq
        rw [show p + q - (q - 1) = p + 1 by omega]
    · intro k p q r x y hxy
      unfold GrEquiv at hxy ⊢
      have hs := h.mult k (p + 1) (p + q) r hxy
      rw [gM.smul_add, gM.smul_neg] at hs
      exact transport_filt gM F (Nat.add_assoc k p q).symm ((k + p) + 1) _ _ hs
    · intro n a ha k r hr hz
      exact ha k r hr (hz.symm ▸ h.zero_mem (k + 1) (k + n))
  · intro R H B gR gH gB piStar iStar hmul hpos
    have hz : ∀ {k n} (r : R k) (a : H n), 1 ≤ k →
        iStar (gH.mul (piStar r) a) = gB.ab.zero (k + n) := by
      intro k n r a hk
      rw [hmul, hpos r hk, gB.zero_mul]
    refine ⟨hz, ?_⟩
    intro Bmod k n r a hk hn hlinear
    exact hn ((hlinear r a).symm.trans (hz r a hk))
  · intro R gR E S
    constructor
    · intro n b ht hb
      refine survives S b (fun r p x hr hi => ?_) hb
      exact S.imD_vanish_of_row_zero r p n x hr
        (S.row_zero_prop r (n + r - 1) hr (ht _ (by omega))) hi
    · intro n b h hb
      exact survives S b h hb
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have hv := congrArg PolyT.val h
      change (1 : Int) = 0 at hv
      omega
    · intro n x
      rfl
    · intro k n r x
      obtain ⟨h0, h2, h3⟩ :=
        transport_cochain (Nat.add_assoc k n 1).symm (borelMod.smul r (borelD n x))
      apply cochain_eq
      · refine Eq.trans ?_ h0.symm
        change (0 : Int) = r.val * 0
        rw [Int.mul_zero]
      · exact h2.symm
      · refine Eq.trans ?_ h3.symm
        change (0 : Int) = r.val * 0
        rw [Int.mul_zero]
    · intro n r
      rfl
    · intro n r hr
      cases n with
      | zero => exact id
      | succ n =>
        rintro ⟨y, hy⟩
        have hv : 0 = r.val := congrArg BorelCochain.c0 hy
        apply hr
        cases r
        cases hv
        rfl
    · refine ⟨rfl, rfl, ?_⟩
      rintro ⟨y, hy⟩
      have hc : y.c3 = 1 := congrArg BorelCochain.c2 hy
      have hz := y.hc3 (Or.inr (by decide : 1 < 3))
      omega
    · refine ⟨⟨0, 0, 1, fun _ => rfl, fun _ => rfl, ?_⟩, rfl⟩
      exact fun h => False.elim ((by decide : ¬ (3 % 2 = 0 ∨ 3 < 3)) h)
