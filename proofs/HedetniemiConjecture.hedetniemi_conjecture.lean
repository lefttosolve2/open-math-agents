import FormalConjectures.Wikipedia.HedetniemiConjecture
import Mathlib

/-! Counterexample to Hedetniemi's conjecture via Shitov's blow-up + exponential-graph
argument applied to the triangle- and C5-free binary Golay coset graph (N = 2048, alpha <= 576). -/

namespace H0

open SimpleGraph Finset

def blowup {V : Type*} (F : SimpleGraph V) (q : ℕ) : SimpleGraph (V × Fin q) where
  Adj x y := F.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => F.irrefl h) (fun h => h.2 rfl)⟩

def expRel {W : Type*} (G : SimpleGraph W) (C : Type*) (f g : W → C) : Prop :=
  ∀ x y, G.Adj x y → f x ≠ g y

def expGraph {W : Type*} (G : SimpleGraph W) (C : Type*) : SimpleGraph (W → C) where
  Adj f g := f ≠ g ∧ expRel G C f g
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun x y hxy => (h.2 y x hxy.symm).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev Col (q : ℕ) : Type := Option (Fin q ⊕ Fin q) ⊕ Fin (q + 1)

lemma card_col (q : ℕ) : Fintype.card (Col q) = 3 * q + 2 := by
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega

lemma l_egA {W C : Type*} {G : SimpleGraph W}
    (hG : IsEmpty (G.Coloring C)) {f g : W → C} (h : expRel G C f g) : (expGraph G C).Adj f g :=
  ⟨fun heq => hG.false (SimpleGraph.Coloring.mk f fun {x y} hxy => heq ▸ h x y hxy), h⟩

lemma smr {W C : Type*} {G : SimpleGraph W} (hG : IsEmpty (G.Coloring C))
    (Ψ : (expGraph G C).Coloring C) (hΨ : ∀ a : C, Ψ (fun _ => a) = a) (f : W → C) :
    ∃ x, f x = Ψ f := by
  by_contra hne
  exact Ψ.valid (l_egA hG fun x _ _ hx => hne ⟨x, hx⟩) (hΨ (Ψ f)).symm

section Zhu

abbrev Emb (V : Type*) (q : ℕ) := V ↪ Option (Fin q ⊕ Fin q)

variable {V : Type*} {q : ℕ} {F : SimpleGraph V}

def zl (ι : Emb V q) (v : V) (s : Fin q ⊕ Fin q) : Col q :=
  Sum.inl (Equiv.swap (ι v) none (some s))

def zf (ι : Emb V q) (v : V) : Fin q ⊕ Fin (q + 1) → Col q
  | Sum.inl j => zl ι v (Sum.inr j)
  | Sum.inr k => Sum.inr k

lemma zlj {ι : Emb V q} {v : V} {s s' : Fin q ⊕ Fin q} (h : zl ι v s = zl ι v s') : s = s' :=
  Option.some.inj ((Equiv.swap (ι v) none).injective (Sum.inl.inj h))

lemma zln {ι : Emb V q} {v : V} (s : Fin q ⊕ Fin q) : zl ι v s ≠ Sum.inl (ι v) := fun h =>
  Option.some_ne_none s ((Equiv.swap (ι v) none).injective (by rw [Equiv.swap_apply_right]; exact Sum.inl.inj h))

lemma zfj {ι : Emb V q} {v : V} {t t' : Fin q ⊕ Fin (q + 1)} (h : zf ι v t = zf ι v t') : t = t' := by
  rcases t with j | k <;> rcases t' with j' | k'
  · rw [Sum.inr.inj (zlj h)]
  · cases h
  · cases h
  · rw [Sum.inr.inj h]

lemma zfn {ι : Emb V q} {v : V} (t : Fin q ⊕ Fin (q + 1)) (j : Fin q) :
    zf ι v t ≠ zl ι v (Sum.inl j) := fun h => by
  rcases t with j' | k
  · cases zlj h
  · cases h

def zn (F : SimpleGraph V) (v x : V) : Prop := x = v ∨ F.Adj v x ∨ ∃ w, F.Adj v w ∧ F.Adj w x

lemma znom (h5 : ∀ a b c d e, F.Adj a b → F.Adj b c → F.Adj c d → F.Adj d e → F.Adj e a → False)
    {v x y : V} (hx : ¬ F.Adj v x) (hx' : zn F v x) (hy : ¬ F.Adj v y) (hy' : zn F v y) : ¬ F.Adj x y := fun hxy => by
  rcases hx' with rfl | hx' | ⟨w, hw, hwx⟩
  · exact hy hxy
  · exact hx hx'
  · rcases hy' with rfl | hy' | ⟨w', hw', hwy⟩
    · exact hx hxy.symm
    · exact hy hy'
    · exact h5 v w x y w' hw hwx hxy hwy.symm hw'.symm

open Classical in
noncomputable def zhu_mu (F : SimpleGraph V) (ι : Emb V q) (v : V)
    (t : Fin q ⊕ Fin (q + 1)) (p : V × Fin q) : Col q :=
  if F.Adj v p.1 then zl ι v (Sum.inr p.2)
  else if zn F v p.1 then zl ι v (Sum.inl p.2) else zf ι v t

open Classical in
noncomputable def zhu_theta (F : SimpleGraph V) (ι : Emb V q) (v : V)
    (k : Fin (q + 1)) (p : V × Fin q) : Col q :=
  if p.1 = v ∨ F.Adj v p.1 then Sum.inr k else Sum.inl (ι v)

def zph (ι : Emb V q) (p : V × Fin q) : Col q := Sum.inl (ι p.1)

lemma zma {ι : Emb V q} {v : V} {t : Fin q ⊕ Fin (q + 1)}
    {p : V × Fin q} (h : F.Adj v p.1) : zhu_mu F ι v t p = zl ι v (Sum.inr p.2) := by
  unfold zhu_mu; rw [if_pos h]

lemma zmm {ι : Emb V q} {v : V} {t : Fin q ⊕ Fin (q + 1)}
    {p : V × Fin q} (h : ¬ F.Adj v p.1) (h' : zn F v p.1) :
    zhu_mu F ι v t p = zl ι v (Sum.inl p.2) := by
  unfold zhu_mu; rw [if_neg h, if_pos h']

lemma zmf {ι : Emb V q} {v : V} {t : Fin q ⊕ Fin (q + 1)}
    {p : V × Fin q} (h : ¬ zn F v p.1) : zhu_mu F ι v t p = zf ι v t := by
  unfold zhu_mu; rw [if_neg fun h' => h (Or.inr (Or.inl h')), if_neg h]

lemma zc (F : SimpleGraph V) (v x : V) : F.Adj v x ∨ (¬ F.Adj v x ∧ zn F v x) ∨ ¬ zn F v x := by
  by_cases h : F.Adj v x; · exact Or.inl h
  by_cases h' : zn F v x; · exact Or.inr (Or.inl ⟨h, h'⟩)
  exact Or.inr (Or.inr h')

lemma zme {ι : Emb V q}
    (h3 : ∀ a b c, F.Adj a b → F.Adj b c → F.Adj c a → False)
    (h5 : ∀ a b c d e, F.Adj a b → F.Adj b c → F.Adj c d → F.Adj d e → F.Adj e a → False)
    (v : V) {t t' : Fin q ⊕ Fin (q + 1)} (htt : t ≠ t') :
    expRel (blowup F q) (Col q) (zhu_mu F ι v t) (zhu_mu F ι v t') := by
  rintro ⟨x, j⟩ ⟨y, j'⟩ hadj heq
  rcases zc F v x with hx | ⟨hx, hx'⟩ | hx
  · rw [zma hx] at heq; rcases zc F v y with hy | ⟨hy, hy'⟩ | hy
    · rw [zma hy] at heq; have hj := Sum.inr.inj (zlj heq)
      rcases hadj with h | ⟨_, h⟩; exact h3 v x y hx h hy.symm; exact h hj
    · rw [zmm hy hy'] at heq; cases zlj heq
    · rcases hadj with h | ⟨rfl, _⟩; exact hy (Or.inr (Or.inr ⟨x, hx, h⟩)); exact hy (Or.inr (Or.inl hx))
  · rw [zmm hx hx'] at heq; rcases zc F v y with hy | ⟨hy, hy'⟩ | hy
    · rw [zma hy] at heq; cases zlj heq
    · rw [zmm hy hy'] at heq; have hj := Sum.inl.inj (zlj heq)
      rcases hadj with h | ⟨_, h⟩; exact znom h5 hx hx' hy hy' h; exact h hj
    · rw [zmf hy] at heq; exact zfn t' j heq.symm
  · rw [zmf hx] at heq; rcases zc F v y with hy | ⟨hy, hy'⟩ | hy
    · rcases hadj with h | ⟨rfl, _⟩; exact hx (Or.inr (Or.inr ⟨y, hy, h.symm⟩)); exact hx (Or.inr (Or.inl hy))
    · rw [zmm hy hy'] at heq; exact zfn t j' heq
    · rw [zmf hy] at heq; exact htt (zfj heq)

lemma ztm {ι : Emb V q} (v : V) (k : Fin (q + 1)) :
    expRel (blowup F q) (Col q) (zhu_theta F ι v k) (zhu_mu F ι v (Sum.inr k)) := by
  rintro ⟨x, j⟩ ⟨y, j'⟩ hadj heq
  by_cases hx : x = v ∨ F.Adj v x
  · simp only [zhu_theta, hx, ↓reduceIte] at heq
    rcases zc F v y with hy | ⟨hy, hy'⟩ | hy
    · rw [zma hy] at heq; cases heq
    · rw [zmm hy hy'] at heq; cases heq
    · apply hy; rcases hadj with h | ⟨rfl, _⟩
      · rcases hx with rfl | hx; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨x, hx, h⟩)
      · rcases hx with rfl | hx; exact Or.inl rfl; exact Or.inr (Or.inl hx)
  · simp only [zhu_theta, hx, ↓reduceIte] at heq
    rcases zc F v y with hy | ⟨hy, hy'⟩ | hy
    · rw [zma hy] at heq; exact zln _ heq.symm
    · rw [zmm hy hy'] at heq; exact zln _ heq.symm
    · rw [zmf hy] at heq; cases heq

lemma ztp {ι : Emb V q} (v : V) (k : Fin (q + 1)) :
    expRel (blowup F q) (Col q) (zhu_theta F ι v k) (zph ι) := by
  rintro ⟨x, j⟩ ⟨y, j'⟩ hadj heq
  by_cases hx : x = v ∨ F.Adj v x
  · simp only [zhu_theta, hx, ↓reduceIte] at heq; cases heq
  · simp only [zhu_theta, hx, ↓reduceIte] at heq
    have hvy : v = y := ι.injective (Sum.inl.inj heq); subst hvy
    rcases hadj with h | ⟨h, _⟩; exact hx (Or.inr h.symm); exact hx (Or.inl h)

lemma l_empty [Fintype V] (F : SimpleGraph V) (q : ℕ) (hcard : Fintype.card V ≤ 2 * q + 1)
    (h3 : ∀ a b c, F.Adj a b → F.Adj b c → F.Adj c a → False)
    (h5 : ∀ a b c d e, F.Adj a b → F.Adj b c → F.Adj c d → F.Adj d e → F.Adj e a → False)
    (hG : IsEmpty ((blowup F q).Coloring (Col q))) :
    IsEmpty ((expGraph (blowup F q) (Col q)).Coloring (Col q)) := by
  refine ⟨fun Ψ0 => ?_⟩
  have hc : Fintype.card V ≤ Fintype.card (Option (Fin q ⊕ Fin q)) := by simp; omega
  obtain ⟨ι⟩ : Nonempty (Emb V q) := Function.Embedding.nonempty_of_card_le hc
  classical
  let σ : Col q → Col q := fun a => Ψ0 (fun _ => a)
  have hσ : Function.Injective σ := fun a b hab => by
    by_contra hne; exact Ψ0.valid (l_egA hG fun _ _ _ => hne) hab
  let e : Col q ≃ Col q := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
  let Ψ : (expGraph (blowup F q) (Col q)).Coloring (Col q) :=
    SimpleGraph.Coloring.mk (fun f => e.symm (Ψ0 f)) fun hfg heq => Ψ0.valid hfg (e.symm.injective heq)
  have hΨ (a : Col q) : Ψ (fun _ => a) = a := e.symm_apply_apply a
  obtain ⟨p, hp⟩ := smr hG Ψ hΨ (zph ι)
  have hpk : ∃ k : Fin (q + 1), Ψ (zhu_mu F ι p.1 (Sum.inr k)) = Sum.inr k := by
    by_contra H
    have hall : ∀ t : Fin q ⊕ Fin (q + 1), ∃ s, Ψ (zhu_mu F ι p.1 t) = zl ι p.1 s := fun t => by
      obtain ⟨r, hr⟩ := smr hG Ψ hΨ (zhu_mu F ι p.1 t)
      rcases zc F p.1 r.1 with h | ⟨h, h'⟩ | h
      · exact ⟨_, hr.symm.trans (zma h)⟩
      · exact ⟨_, hr.symm.trans (zmm h h')⟩
      · rcases t with j | k
        · exact ⟨Sum.inr j, hr.symm.trans (zmf h)⟩
        · exact absurd ⟨k, hr.symm.trans (zmf h)⟩ H
    choose s hs using hall
    have hinj : Function.Injective s := fun t t' hst => by
      by_contra htt
      exact Ψ.valid (l_egA hG (zme h3 h5 p.1 htt)) (by rw [hs t, hs t', hst])
    have hle := Fintype.card_le_of_injective s hinj
    simp only [Fintype.card_sum, Fintype.card_fin] at hle; omega
  obtain ⟨k, hk⟩ := hpk
  obtain ⟨p', hp'⟩ := smr hG Ψ hΨ (zhu_theta F ι p.1 k)
  rcases show zhu_theta F ι p.1 k p' = Sum.inr k ∨ zhu_theta F ι p.1 k p' = Sum.inl (ι p.1) by
      unfold zhu_theta; split_ifs <;> simp with h | h
  · exact Ψ.valid (l_egA hG (ztm p.1 k)) (hp'.symm.trans (h.trans hk.symm))
  · exact Ψ.valid (l_egA hG (ztp p.1 k)) (hp'.symm.trans (h.trans hp))

end Zhu

def hm : Fin 23 → ℕ :=
  ![1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 739, 1478, 367, 734, 1468, 411, 822, 1644,
    1595, 1685, 1993, 1393]

abbrev Vec : Type := Fin 11 → ZMod 2
def toVec (n : ℕ) : Vec := fun k => if n.testBit k then 1 else 0
def h (i : Fin 23) : Vec := toVec (hm i)

lemma gtx (a b : ℕ) : toVec (a ^^^ b) = toVec a + toVec b := by
  funext k; simp only [toVec, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit k <;> cases b.testBit k <;> decide

lemma gti {a b : ℕ} (ha : a < 2 ^ 11) (hb : b < 2 ^ 11) (hab : toVec a = toVec b) : a = b :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < 11
    · have e := congrFun hab ⟨i, hi⟩; simp only [toVec] at e
      revert e; cases a.testBit i <;> cases b.testBit i <;> decide
    · have h2 : 2 ^ 11 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha h2), Nat.testBit_lt_two_pow (lt_of_lt_of_le hb h2)]

lemma getv (u : Vec) : ∃ n : Fin 2048, toVec n = u := by
  refine ⟨⟨Nat.ofBits fun k : Fin 11 => decide (u k = 1), Nat.ofBits_lt_two_pow _⟩, funext fun k => ?_⟩
  simp only [toVec, Nat.testBit_ofBits_lt _ _ k.isLt]; generalize u k = x; revert x; decide

lemma ghl : ∀ i : Fin 23, hm i < 2 ^ 11 := by decide

def gps : ℕ := (List.finRange 23).foldl (fun acc l =>
  (List.finRange 23).foldl (fun acc m => acc ||| (1 <<< (hm l ^^^ hm m))) acc) 0

set_option maxRecDepth 100000 in
lemma gpp : ∀ l m : Fin 23, gps.testBit (hm l ^^^ hm m) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma gpt : ∀ i j k : Fin 23, gps.testBit (hm i ^^^ hm j ^^^ hm k) = false := by decide +kernel

lemma no_five (i j k l m : Fin 23) : h i + h j + h k + h l + h m ≠ 0 := fun hs => by
  have e : h i + h j + h k = h l + h m := by rw [← sub_eq_zero, CharTwo.sub_eq_add, ← hs]; abel
  simp only [h, ← gtx] at e
  have t := gpt i j k
  rw [gti (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (ghl i) (ghl j)) (ghl k))
    (Nat.xor_lt_two_pow (ghl l) (ghl m)) e, gpp l m] at t
  exact Bool.noConfusion t

lemma no_three (i j k : Fin 23) : h i + h j + h k ≠ 0 := fun hs =>
  no_five i j k i i (by rw [hs, zero_add, CharTwo.add_self_eq_zero])

def graph : SimpleGraph Vec where
  Adj x y := ∃ i, x + y = h i
  symm := ⟨fun x y ⟨i, hi⟩ => ⟨i, add_comm x y ▸ hi⟩⟩
  loopless := ⟨fun x ⟨i, hi⟩ => by
    have e : h i = 0 := by rw [← hi]; exact CharTwo.add_self_eq_zero x
    exact no_three i i i (by rw [e, add_zero, add_zero])⟩

lemma n3 (a b c : Vec) : graph.Adj a b → graph.Adj b c → graph.Adj c a → False := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
  refine no_three i j k ?_
  rw [← hi, ← hj, ← hk, show a + b + (b + c) + (c + a) = (a + a) + (b + b) + (c + c) by abel]
  simp only [CharTwo.add_self_eq_zero]

lemma n5 (a b c d e : Vec) : graph.Adj a b → graph.Adj b c → graph.Adj c d →
    graph.Adj d e → graph.Adj e a → False := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ ⟨m, hm'⟩
  refine no_five i j k l m ?_
  rw [← hi, ← hj, ← hk, ← hl, ← hm',
    show a + b + (b + c) + (c + d) + (d + e) + (e + a) =
      (a + a) + (b + b) + (c + c) + (d + d) + (e + e) by abel]
  simp only [CharTwo.add_self_eq_zero]

def chi (u z : Vec) : ℤ := if u ⬝ᵥ z = 0 then 1 else -1

lemma gcar (u z z' : Vec) : chi u (z + z') = chi u z * chi u z' := by
  unfold chi; rw [dotProduct_add]; generalize u ⬝ᵥ z = a; generalize u ⬝ᵥ z' = b; revert a b; decide

lemma gcal (u u' z : Vec) : chi (u + u') z = chi u z * chi u' z := by
  unfold chi; rw [add_dotProduct]; generalize u ⬝ᵥ z = a; generalize u' ⬝ᵥ z = b; revert a b; decide

lemma gc : Fintype.card Vec = 2048 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num

lemma sum_chi (z : Vec) : ∑ u : Vec, chi u z = if z = 0 then 2048 else 0 := by
  split_ifs with hz
  · subst hz; simp only [chi, dotProduct_zero, if_true, sum_const, card_univ, gc]; norm_num
  · obtain ⟨k, hk⟩ : ∃ k, z k ≠ 0 := by_contra fun hc => hz (funext fun k => by_contra fun hk => hc ⟨k, hk⟩)
    have hk1 : z k = 1 := by revert hk; generalize z k = a; revert a; decide
    have he : chi (Pi.single k 1) z = -1 := by simp [chi, single_dotProduct, hk1]
    have e := Equiv.sum_comp (Equiv.addRight (Pi.single k (1 : ZMod 2))) (fun u => chi u z)
    simp only [Equiv.coe_addRight, gcal, he] at e
    rw [← sum_mul] at e; linarith

def gp (m : ℕ) : Bool := (27030 >>> ((m ^^^ (m >>> 4) ^^^ (m >>> 8)) % 16)) % 2 == 1
def gw (n : ℕ) : ℕ := (List.finRange 23).countP fun i => gp (n &&& hm i)

set_option maxRecDepth 100000 in
lemma gwl : ∀ n : Fin 2048, gw n ≤ 16 := by decide +kernel

set_option maxRecDepth 100000 in
lemma gpe : ∀ m : Fin 2048, gp m =
    (((List.finRange 11).countP fun k : Fin 11 => (m : ℕ).testBit k) % 2 == 1) := by decide +kernel

lemma gsi {α R : Type*} [Semiring R] (p : α → Bool) (l : List α) :
    (l.map fun k => if p k then (1 : R) else 0).sum = (l.countP p : R) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]; cases p a <;> simp [add_comm]

lemma gd (n a : ℕ) : toVec n ⬝ᵥ toVec a =
    (((List.finRange 11).countP fun k : Fin 11 => (n &&& a).testBit k : ℕ) : ZMod 2) := by
  rw [← gsi, dotProduct, Fin.sum_univ_def]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  simp only [toVec, Nat.testBit_and]; cases n.testBit k <;> cases a.testBit k <;> simp

lemma gctv (n : ℕ) (hn : n < 2048) (i : Fin 23) :
    chi (toVec n) (h i) = if gp (n &&& hm i) then -1 else 1 := by
  have e := gpe ⟨n &&& hm i, lt_of_le_of_lt Nat.and_le_left hn⟩
  simp only at e; rw [e, chi, h, gd]
  generalize (List.finRange 11).countP _ = c
  rcases Nat.even_or_odd c with hc | hc
  · rw [if_pos (ZMod.natCast_eq_zero_iff_even.mpr hc)]; simp [Nat.even_iff.mp hc]
  · rw [if_neg fun hz => Nat.not_even_iff_odd.mpr hc (ZMod.natCast_eq_zero_iff_even.mp hz)]; simp [Nat.odd_iff.mp hc]

lemma n9l (u : Vec) : -9 ≤ ∑ i : Fin 23, chi u (h i) := by
  obtain ⟨n, rfl⟩ := getv u
  have e (i : Fin 23) : chi (toVec n) (h i) = 1 - 2 * (if gp (n &&& hm i) then (1 : ℤ) else 0) := by
    rw [gctv n n.isLt i]; cases gp (n &&& hm i) <;> simp
  simp only [e, sum_sub_distrib, ← mul_sum, Fin.sum_univ_def, gsi]
  have hw : (gw n : ℤ) ≤ 16 := by exact_mod_cast gwl ⟨n, n.isLt⟩
  change _ ≤ 23 - 2 * (gw n : ℤ); linarith

lemma gk (I : Finset Vec) (c : Vec) :
    ∑ u : Vec, (∑ x ∈ I, chi u x) * (∑ y ∈ I, chi u y) * chi u c =
      ∑ x ∈ I, ∑ y ∈ I, if x + y + c = 0 then (2048 : ℤ) else 0 := by
  have e (u : Vec) : (∑ x ∈ I, chi u x) * (∑ y ∈ I, chi u y) * chi u c =
      ∑ x ∈ I, ∑ y ∈ I, chi u (x + y + c) := by
    rw [sum_mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by rw [sum_mul]; exact sum_congr rfl fun _ _ => by rw [gcar, gcar]
  simp only [e]; rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_chi _

lemma icl (I : Finset Vec) (hI : graph.IsIndepSet (I : Set Vec)) : I.card ≤ 576 := by
  let f (u : Vec) := ∑ x ∈ I, chi u x
  have h1 : ∑ u : Vec, f u * f u = 2048 * (I.card : ℤ) := by
    have k := gk I 0
    simp only [show ∀ u, chi u 0 = 1 from fun _ => by simp [chi], mul_one, add_zero] at k
    have e (x : Vec) (hx : x ∈ I) : (∑ y ∈ I, if x + y = 0 then (2048 : ℤ) else 0) = 2048 := by
      simp only [show ∀ y : Vec, (x + y = 0) ↔ (x = y) from fun _ => CharTwo.add_eq_zero, sum_ite_eq, hx, if_true]
    rw [show (∑ u : Vec, f u * f u) = _ from k, sum_congr rfl e, sum_const, nsmul_eq_mul, mul_comm]
  have h2 (i : Fin 23) : ∑ u : Vec, f u * f u * chi u (h i) = 0 := by
    rw [show (∑ u : Vec, f u * f u * chi u (h i)) = _ from gk I (h i)]
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg fun hxy => ?_
    have adj : graph.Adj x y := ⟨i, by rw [← sub_eq_zero, CharTwo.sub_eq_add]; exact hxy⟩
    exact hI hx hy (graph.ne_of_adj adj) adj
  have h3 : ∑ u : Vec, f u * f u * (∑ i : Fin 23, chi u (h i) + 9) = 9 * 2048 * (I.card : ℤ) := by
    have e (u : Vec) : f u * f u * (∑ i : Fin 23, chi u (h i) + 9) =
        ∑ i : Fin 23, f u * f u * chi u (h i) + 9 * (f u * f u) := by rw [mul_add, mul_sum]; ring
    rw [sum_congr rfl fun u _ => e u, sum_add_distrib, sum_comm, sum_eq_zero fun i _ => h2 i, ← mul_sum, h1]; ring
  have h4 := single_le_sum (f := fun u : Vec => f u * f u * (∑ i : Fin 23, chi u (h i) + 9))
    (fun u _ => mul_nonneg (mul_self_nonneg _) (by linarith [n9l u])) (mem_univ (0 : Vec))
  have hc0 (z : Vec) : chi 0 z = 1 := by simp [chi]
  have hf0 : f 0 = (I.card : ℤ) := by simp only [f, hc0, sum_const, nsmul_eq_mul, mul_one]
  have hz0 : ∑ i : Fin 23, chi 0 (h i) + 9 = 32 := by
    simp only [hc0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; norm_num
  rw [hf0, hz0, h3] at h4
  have h5 : (I.card : ℤ) ≤ 576 := by
    by_contra hc; replace hc := not_le.mp hc
    nlinarith [mul_pos (sub_pos.mpr hc) (show (0 : ℤ) < I.card by linarith)]
  exact_mod_cast h5

open HedetniemiConjecture in
set_option maxRecDepth 100000 in
lemma main : ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (G : SimpleGraph α) (H : SimpleGraph β),
    (tensorProd G H).chromaticNumber < min G.chromaticNumber H.chromaticNumber := by
  let q := 1024; let m := 576
  let G := blowup graph q; let H := expGraph G (Col q)
  have key : ∀ {W : Type} (K : SimpleGraph W), IsEmpty (K.Coloring (Col q)) →
      ((3 * q + 2 : ℕ) : ℕ∞) < K.chromaticNumber := fun K hK =>
    lt_of_not_ge fun hle => hK.elim ((chromaticNumber_le_iff_colorable.mp hle).toColoring (card_col q).ge)
  have hG : IsEmpty (G.Coloring (Col q)) := ⟨fun κ => by
    classical
    have hK (a : Col q) : (univ.filter fun p : Vec × Fin q => κ p = a).card ≤ m := by
      set K := univ.filter fun p : Vec × Fin q => κ p = a
      have hinj : Set.InjOn Prod.fst (K : Set (Vec × Fin q)) := fun p hp p' hp' he => by
        simp only [K, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hp'
        by_contra hne
        exact κ.valid (Or.inr ⟨he, fun hj => hne (Prod.ext he hj)⟩) (hp.trans hp'.symm)
      rw [← card_image_of_injOn hinj]
      refine icl _ fun x hx y hy _ hadj => ?_
      simp only [coe_image, Set.mem_image, mem_coe, K, mem_filter, mem_univ, true_and] at hx hy
      obtain ⟨p, hp, rfl⟩ := hx; obtain ⟨p', hp', rfl⟩ := hy
      exact κ.valid (Or.inl hadj) (hp.trans hp'.symm)
    have hcnt : Fintype.card Vec * q ≤ Fintype.card (Col q) * m := calc
      Fintype.card Vec * q = Fintype.card (Vec × Fin q) := by simp
      _ = ∑ a : Col q, (univ.filter fun p : Vec × Fin q => κ p = a).card :=
          (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).trans rfl
      _ ≤ ∑ _a : Col q, m := sum_le_sum fun a _ => hK a
      _ = Fintype.card (Col q) * m := by simp
    rw [card_col, gc] at hcnt; omega⟩
  have hH := l_empty graph q (by rw [gc]; norm_num) n3 n5 hG
  have hprod : (tensorProd G H).chromaticNumber ≤ ((3 * q + 2 : ℕ) : ℕ∞) := by
    have := (Coloring.mk (fun p : (Vec × Fin q) × ((Vec × Fin q) → Col q) => p.2 p.1)
      fun {_ _} h => h.2.2 _ _ h.1 : (tensorProd G H).Coloring (Col q)).colorable
    rw [card_col] at this; exact chromaticNumber_le_iff_colorable.mpr this
  exact ⟨_, _, inferInstance, inferInstance, G, H,
    lt_min (lt_of_le_of_lt hprod (key _ hG)) (lt_of_le_of_lt hprod (key _ hH))⟩

end H0

theorem OMA.solution : type_of% @HedetniemiConjecture.hedetniemi_conjecture := fun h =>
  let ⟨α, β, i1, i2, G, H, hlt⟩ := H0.main
  (ne_of_lt hlt) (@h α β i1 i2 G H)
