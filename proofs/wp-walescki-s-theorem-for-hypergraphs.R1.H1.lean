import OMAReductions.R_wp_walescki_s_theorem_for_hypergraphs_R1

open OMA.S_wp_walescki_s_theorem_for_hypergraphs

namespace WaleckiAux

lemma window_two {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    window 2 σ i = {σ i, σ ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩} := by
  ext x
  simp only [window, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
    Finset.mem_insert, Finset.mem_singleton]
  have h0 : (⟨(i.val + (0 : Fin 2).val) % n, Nat.mod_lt _ i.pos⟩ : Fin n) = i := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt i.isLt]
  rw [h0]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

variable (k : ℕ) [NeZero (2 * k)]

def emb (z : ZMod (2 * k)) : Fin (2 * k + 1) :=
  ⟨z.val, by have := ZMod.val_lt z; omega⟩

lemma emb_inj {x y : ZMod (2 * k)} (h : emb k x = emb k y) : x = y := by
  apply ZMod.val_injective
  have := congrArg Fin.val h
  simpa [emb] using this

lemma emb_ne_last (x : ZMod (2 * k)) : emb k x ≠ Fin.last (2 * k) := by
  intro h
  have := congrArg Fin.val h
  simp [emb] at this
  have := ZMod.val_lt x
  omega

def pos (c : ℕ) (j : ℕ) : ZMod (2 * k) :=
  if j % 2 = 0 then (c : ZMod (2 * k)) + ((j / 2 : ℕ) : ZMod (2 * k))
  else (c : ZMod (2 * k)) - ((j / 2 : ℕ) : ZMod (2 * k))

def g (c : ℕ) (j : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  if j.val = 0 then Fin.last (2 * k) else emb k (pos k c j.val)

lemma g_zero (c : ℕ) (h : 0 < 2 * k + 1) : g k c ⟨0, h⟩ = Fin.last (2 * k) := by
  simp [g]

lemma g_even (c t : ℕ) (ht : 0 < t) (h : 2 * t < 2 * k + 1) :
    g k c ⟨2 * t, h⟩ = emb k ((c : ZMod (2 * k)) + (t : ZMod (2 * k))) := by
  have h1 : (2 * t) ≠ 0 := by omega
  have h2 : (2 * t) % 2 = 0 := by omega
  have h3 : (2 * t) / 2 = t := by omega
  simp [g, pos, h1, h2, h3]

lemma g_odd (c t : ℕ) (h : 2 * t + 1 < 2 * k + 1) :
    g k c ⟨2 * t + 1, h⟩ = emb k ((c : ZMod (2 * k)) - (t : ZMod (2 * k))) := by
  have h2 : (2 * t + 1) % 2 = 1 := by omega
  have h3 : (2 * t + 1) / 2 = t := by omega
  simp [g, pos, h2, h3]

lemma zcast_val (z : ZMod (2 * k)) : ((z.val : ℕ) : ZMod (2 * k)) = z := ZMod.natCast_zmod_val z

lemma two_k_zero : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self _

lemma g_surj (c : ℕ) (hk : 0 < k) : Function.Surjective (g k c) := by
  intro y
  by_cases hy : y = Fin.last (2 * k)
  · exact ⟨⟨0, by omega⟩, by rw [g_zero, hy]⟩
  have hyl : y.val < 2 * k := by
    have := y.isLt
    have : y.val ≠ 2 * k := fun e => hy (Fin.ext (by simp [e]))
    omega
  let z : ZMod (2 * k) := (y.val : ZMod (2 * k))
  have hyz : emb k z = y := by
    apply Fin.ext
    simp [emb, z, ZMod.val_natCast, Nat.mod_eq_of_lt hyl]
  let t := (z - c).val
  have htl : t < 2 * k := ZMod.val_lt _
  have htz : (t : ZMod (2 * k)) = z - c := zcast_val k _
  by_cases t0 : t = 0
  · refine ⟨⟨2 * 0 + 1, by omega⟩, ?_⟩
    rw [g_odd, ← hyz]
    congr 1
    have : z - c = 0 := by rw [← htz, t0]; simp
    rw [Nat.cast_zero, sub_zero]
    exact (sub_eq_zero.mp this).symm
  by_cases tk : t ≤ k
  · refine ⟨⟨2 * t, by omega⟩, ?_⟩
    rw [g_even k c t (by omega), ← hyz, htz]
    congr 1
    ring
  · refine ⟨⟨2 * (2 * k - t) + 1, by omega⟩, ?_⟩
    rw [g_odd, ← hyz]
    congr 1
    have e : ((2 * k - t : ℕ) : ZMod (2 * k)) = ((2 * k : ℕ) : ZMod (2 * k)) - (t : ZMod (2 * k)) := by
      rw [Nat.cast_sub (by omega)]
    rw [e, two_k_zero, htz]
    ring


lemma window_pair {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : j.val = (i.val + 1) % n) : window 2 σ i = {σ i, σ j} := by
  rw [window_two]
  congr 3
  exact Fin.ext hij.symm

noncomputable def sig (hk : 0 < k) (c : Fin k) : Equiv.Perm (Fin (2 * k + 1)) :=
  Equiv.ofBijective (g k c.val)
    ⟨Finite.injective_iff_surjective.mpr (g_surj k c.val hk), g_surj k c.val hk⟩

lemma sig_apply (hk : 0 < k) (c : Fin k) (j : Fin (2 * k + 1)) : sig k hk c j = g k c.val j := rfl

lemma fin_cases_emb (a : Fin (2 * k + 1)) : a = Fin.last (2 * k) ∨ ∃ z, a = emb k z := by
  by_cases hy : a = Fin.last (2 * k)
  · exact Or.inl hy
  right
  have hyl : a.val < 2 * k := by
    have := a.isLt
    have : a.val ≠ 2 * k := fun e => hy (Fin.ext (by simp [e]))
    omega
  refine ⟨(a.val : ZMod (2 * k)), ?_⟩
  apply Fin.ext
  simp [emb, ZMod.val_natCast, Nat.mod_eq_of_lt hyl]

lemma cover_inf (hk : 0 < k) (z : ZMod (2 * k)) :
    ∃ p : Fin k × Fin (2 * k + 1), window 2 (sig k hk p.1) p.2 = {Fin.last (2 * k), emb k z} := by
  have hw := ZMod.val_lt z
  by_cases hwk : z.val < k
  · refine ⟨(⟨z.val, hwk⟩, ⟨0, by omega⟩), ?_⟩
    rw [window_pair _ _ ⟨2 * 0 + 1, by omega⟩ (by simp; exact (Nat.mod_eq_of_lt (by omega)).symm)]
    rw [sig_apply, sig_apply, g_zero, g_odd]
    simp [zcast_val]
  · refine ⟨(⟨z.val - k, by omega⟩, ⟨2 * k, by omega⟩), ?_⟩
    rw [window_pair _ _ ⟨0, by omega⟩ (by simp)]
    rw [sig_apply, sig_apply, g_zero, g_even k _ k hk]
    have e : ((z.val - k : ℕ) : ZMod (2 * k)) + (k : ZMod (2 * k)) = z := by
      rw [Nat.cast_sub (by omega), zcast_val]; ring
    simp only [Fin.val_mk, e]
    exact Finset.pair_comm _ _

lemma cover_even (hk : 0 < k) (c : Fin k) (t : ℕ) (ht0 : 0 < t) (htk : t < k)
    (x y : ZMod (2 * k)) (hx : x = (c.val : ZMod (2 * k)) + t) (hy : y = (c.val : ZMod (2 * k)) - t) :
    ∃ p : Fin k × Fin (2 * k + 1), window 2 (sig k hk p.1) p.2 = {emb k x, emb k y} := by
  refine ⟨(c, ⟨2 * t, by omega⟩), ?_⟩
  rw [window_pair _ _ ⟨2 * t + 1, by omega⟩ (by simp; exact (Nat.mod_eq_of_lt (by omega)).symm)]
  rw [sig_apply, sig_apply, g_even k _ t ht0, g_odd, hx, hy]

lemma cover_odd (hk : 0 < k) (c : Fin k) (t : ℕ) (htk : t < k)
    (x y : ZMod (2 * k)) (hx : x = (c.val : ZMod (2 * k)) - t)
    (hy : y = (c.val : ZMod (2 * k)) + ((t + 1 : ℕ) : ZMod (2 * k))) :
    ∃ p : Fin k × Fin (2 * k + 1), window 2 (sig k hk p.1) p.2 = {emb k x, emb k y} := by
  refine ⟨(c, ⟨2 * t + 1, by omega⟩), ?_⟩
  rw [window_pair _ _ ⟨2 * (t + 1), by omega⟩ (by simp; exact (Nat.mod_eq_of_lt (by omega)).symm)]
  rw [sig_apply, sig_apply, g_even k _ (t + 1) (by omega), g_odd, hx, hy]

lemma cover_fin (hk : 0 < k) (x y : ZMod (2 * k)) (hxy : x ≠ y) :
    ∃ p : Fin k × Fin (2 * k + 1), window 2 (sig k hk p.1) p.2 = {emb k x, emb k y} := by
  have hs := ZMod.val_lt (x + y)
  have hsc : (((x + y).val : ℕ) : ZMod (2 * k)) = x + y := zcast_val k _
  set s := (x + y).val with hsdef
  have hc : s / 2 < k := by omega
  let c : Fin k := ⟨s / 2, hc⟩
  have hkk : ((k : ℕ) : ZMod (2 * k)) + (k : ZMod (2 * k)) = 0 := by
    have := two_k_zero k
    push_cast at this
    rw [← this]; ring
  rcases Nat.even_or_odd' s with ⟨c', hc' | hc'⟩
  · have hcc : s / 2 = c' := by omega
    have hsum : x + y = 2 * (c.val : ZMod (2 * k)) := by
      rw [← hsc, hc']; simp [c, hcc]
    have h1 := zcast_val k (x - (c.val : ZMod (2 * k)))
    have hl1 := ZMod.val_lt (x - (c.val : ZMod (2 * k)))
    set t := (x - (c.val : ZMod (2 * k))).val
    have t0 : t ≠ 0 := by
      intro e
      rw [e, Nat.cast_zero] at h1
      apply hxy
      linear_combination -hsum - 2 * h1
    have tk : t ≠ k := by
      intro e
      rw [e] at h1
      apply hxy
      linear_combination -hsum - 2 * h1 + hkk
    by_cases htk : t < k
    · exact cover_even k hk c t (by omega) htk x y (by rw [h1]; ring) (by linear_combination hsum + h1)
    · rw [Finset.pair_comm]
      refine cover_even k hk c (2 * k - t) (by omega) (by omega) y x ?_ ?_
      · rw [Nat.cast_sub (by omega), h1]
        have := two_k_zero k
        linear_combination hsum - this
      · rw [Nat.cast_sub (by omega), h1]
        have := two_k_zero k
        linear_combination this
  · have hcc : s / 2 = c' := by omega
    have hsum : x + y = 2 * (c.val : ZMod (2 * k)) + 1 := by
      rw [← hsc, hc']; simp [c, hcc]
    have h1 := zcast_val k ((c.val : ZMod (2 * k)) - x)
    have hl1 := ZMod.val_lt ((c.val : ZMod (2 * k)) - x)
    set t := ((c.val : ZMod (2 * k)) - x).val
    by_cases htk : t < k
    · refine cover_odd k hk c t htk x y (by linear_combination h1) ?_
      push_cast
      linear_combination hsum - h1
    · rw [Finset.pair_comm]
      refine cover_odd k hk c (2 * k - 1 - t) (by omega) y x ?_ ?_
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), h1]
        have := two_k_zero k
        push_cast at this ⊢
        linear_combination hsum + this
      · rw [show 2 * k - 1 - t + 1 = 2 * k - t by omega, Nat.cast_sub (by omega), h1]
        have := two_k_zero k
        linear_combination -this

lemma card_window (hk : 0 < k) (p : Fin k × Fin (2 * k + 1)) :
    (window 2 (sig k hk p.1) p.2).card = 2 := by
  have hi := p.2.isLt
  rw [window_two]
  apply Finset.card_pair
  intro e
  have := congrArg Fin.val ((sig k hk p.1).injective e)
  simp only at this
  by_cases h : p.2.val + 1 < 2 * k + 1
  · rw [Nat.mod_eq_of_lt h] at this
    omega
  · have h' : p.2.val + 1 = 2 * k + 1 := by omega
    rw [h', Nat.mod_self] at this
    omega

end WaleckiAux

open WaleckiAux

theorem OMA.solution : OMA.R_wp_walescki_s_theorem_for_hypergraphs_R1.H1 := by
  intro n hn hdvd
  have hodd : n % 2 = 1 := by
    by_contra he
    obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a := ⟨n / 2, by omega⟩
    rw [Nat.choose_two_right] at hdvd
    have e : 2 * a * (2 * a - 1) / 2 = a * (2 * a - 1) := by
      rw [mul_assoc]; exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [e, mul_comm 2 a] at hdvd
    have := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < a) hdvd
    omega
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have hk : 0 < k := by omega
  have : NeZero (2 * k) := ⟨by omega⟩
  refine ⟨k, sig k hk, ?_⟩
  have cover : ∀ s : Finset (Fin (2 * k + 1)), s.card = 2 →
      ∃ p : Fin k × Fin (2 * k + 1), window 2 (sig k hk p.1) p.2 = s := by
    intro s hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    rcases fin_cases_emb k a with ha | ⟨x, ha⟩ <;> rcases fin_cases_emb k b with hb | ⟨y, hb⟩
    · exact absurd (ha.trans hb.symm) hab
    · rw [ha, hb]; exact cover_inf k hk y
    · rw [ha, hb, Finset.pair_comm]; exact cover_inf k hk x
    · rw [ha, hb]
      exact cover_fin k hk x y (fun e => hab (by rw [ha, hb, e]))
  have hcard : (Finset.univ : Finset (Fin k × Fin (2 * k + 1))).card ≤
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin (2 * k + 1)))).card := by
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.choose_two_right]
    apply le_of_eq
    symm
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    rw [show 2 * k + 1 - 1 = 2 * k by omega]
    ring
  have inj := Finset.inj_on_of_surj_on_of_card_le
    (s := (Finset.univ : Finset (Fin k × Fin (2 * k + 1))))
    (t := Finset.powersetCard 2 (Finset.univ : Finset (Fin (2 * k + 1))))
    (fun p _ => window 2 (sig k hk p.1) p.2)
    (fun p _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_window k hk p⟩)
    (fun s hs => by
      obtain ⟨p, hp⟩ := cover s (Finset.mem_powersetCard.mp hs).2
      exact ⟨p, Finset.mem_univ _, hp⟩)
    hcard
  intro s hs
  obtain ⟨p, hp⟩ := cover s hs
  refine ⟨p.1, ?_, ?_⟩
  · unfold tightCycleEdges
    exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, hp⟩
  · intro c hc
    unfold tightCycleEdges at hc
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
    have := inj (a₁ := (c, i)) (Finset.mem_univ _) (a₂ := p) (Finset.mem_univ _) (hi.trans hp.symm)
    exact congrArg Prod.fst this
