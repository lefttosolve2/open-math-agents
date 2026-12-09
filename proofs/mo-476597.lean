import OMAStatements.S_mo_476597
import Mathlib

/-!
# Proof of MathOverflow 476597

Resolves whether a path in Kleene's `𝒪` can enumerate all computable elements of Baire space
via uniform diagonalization (`H e = h (fun n => H (g e n))`):
- Conjunct 1 (positive): For the standard recursive predecessor enumeration `gStd`, an
  explicit Type-2 computable diagonalization functional `hFun` produces a uniformly
  computable transfinite iterate `hStarFn` and a maximal path `P ⊆ 𝒪` of order type `ω^2`
  on which `hStarFn` restricts to a bijection onto the computable elements of `ℕ → ℕ`.
- Conjunct 2 (negative): For the zero-padded uniformly computable predecessor enumeration
  `gPad e n = if n < e then 1 else gStd e (n - e)`, continuity of any computable Type-2
  functional `h` forces `H e 0` to be eventually constant on `𝒪`, so no path can enumerate
  all computable reals.
-/

namespace Proof476597

open OMA.S_mo_476597
open Nat.Partrec (Code)

/-! ### Part 1: Kleene's `𝒪`, `<_𝒪`, well-foundedness, and initial-segment linearity -/

lemma two_pow_ne_one {a : ℕ} (ha : 0 < a) : 2 ^ a ≠ 1 := by
  have : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  omega

lemma three_mul_five_pow_ne_one (c : ℕ) : 3 * 5 ^ c ≠ 1 := by
  have : 1 ≤ 5 ^ c := Nat.one_le_pow c 5 (by norm_num)
  omega

lemma two_pow_ne_three_mul_five_pow {a c : ℕ} (ha : 0 < a) : 2 ^ a ≠ 3 * 5 ^ c := by
  intro h
  have hev : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  rw [h] at hev
  have hodd : ¬ (2 ∣ 3 * 5 ^ c) := by
    have h1 : (3 * 5 ^ c) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  exact hodd hev

lemma pow_two_inj {a b : ℕ} (h : 2 ^ a = 2 ^ b) : a = b :=
  Nat.pow_right_injective (by norm_num : 2 ≤ 2) h

lemma three_mul_five_pow_inj {c₁ c₂ : ℕ} (h : 3 * 5 ^ c₁ = 3 * 5 ^ c₂) : c₁ = c₂ :=
  Nat.pow_right_injective (by norm_num : 2 ≤ 5) (Nat.eq_of_mul_eq_mul_left (by norm_num) h)

lemma kleeneLt_pos_right {x y : ℕ} (h : KleeneLt x y) : 0 < y := by
  induction h with
  | succ_zero => norm_num
  | succ_step _ => exact Nat.pow_pos (by norm_num)
  | lim_step_zero _ _ _ _ _ => positivity
  | lim_step_pos _ _ _ _ _ => positivity
  | trans _ _ _ ih2 => exact ih2

lemma kleeneLt_ne_one {x y : ℕ} (h : KleeneLt x y) : y ≠ 1 := by
  induction h with
  | succ_zero => norm_num
  | succ_step h1 => exact two_pow_ne_one (kleeneLt_pos_right h1)
  | lim_step_zero _ _ _ _ _ => exact three_mul_five_pow_ne_one _
  | lim_step_pos _ _ _ _ _ => exact three_mul_five_pow_ne_one _
  | trans _ _ _ ih2 => exact ih2

lemma kleeneO_pos {e : ℕ} (he : KleeneO e) : 0 < e := by
  rcases he with rfl | h
  · norm_num
  · exact kleeneLt_pos_right h

lemma kleeneLt_succ {a : ℕ} (ha : KleeneO a) : KleeneLt a (2 ^ a) := by
  rcases ha with rfl | h
  · exact KleeneLt.succ_zero
  · exact KleeneLt.succ_step h

lemma kleeneO_succ {a : ℕ} (ha : KleeneO a) : KleeneO (2 ^ a) := by
  right
  rcases ha with rfl | h
  · exact KleeneLt.succ_zero
  · exact KleeneLt.trans h (KleeneLt.succ_step h)

lemma kleeneLt_lim {c : ℕ} (φ : ℕ → ℕ)
    (heval : ∀ n, (Code.ofNatCode c).eval n = Part.some (φ n))
    (h0 : KleeneO (φ 0)) (hmono : ∀ n, KleeneLt (φ n) (φ (n + 1))) (n : ℕ) :
    KleeneLt (φ n) (3 * 5 ^ c) := by
  rcases h0 with h0 | h0
  · exact KleeneLt.lim_step_zero φ heval h0 hmono n
  · exact KleeneLt.lim_step_pos φ heval h0 hmono n

lemma kleeneO_lim {c : ℕ} (φ : ℕ → ℕ)
    (heval : ∀ n, (Code.ofNatCode c).eval n = Part.some (φ n))
    (h0 : KleeneO (φ 0)) (hmono : ∀ n, KleeneLt (φ n) (φ (n + 1))) :
    KleeneO (3 * 5 ^ c) := by
  right
  rcases h0 with h0 | h0
  · rw [← h0]
    exact KleeneLt.trans (hmono 0) (KleeneLt.lim_step_zero φ heval h0 hmono 1)
  · exact KleeneLt.trans h0 (KleeneLt.lim_step_pos φ heval h0 hmono 0)

lemma kleeneO_of_lt_left {x y : ℕ} (h : KleeneLt x y) : KleeneO x := by
  induction h with
  | succ_zero => left; rfl
  | succ_step h1 => right; exact h1
  | lim_step_zero φ _ h0 hmono n =>
    induction n with
    | zero => left; exact h0
    | succ k ih =>
      right
      rcases ih with hk | hk
      · exact hk ▸ hmono k
      · exact KleeneLt.trans hk (hmono k)
  | lim_step_pos φ _ h0 hmono n =>
    induction n with
    | zero => right; exact h0
    | succ k ih =>
      right
      rcases ih with hk | hk
      · exact hk ▸ hmono k
      · exact KleeneLt.trans hk (hmono k)
  | trans _ _ ih1 _ => exact ih1

lemma kleeneO_of_lt_right {x y : ℕ} (h : KleeneLt x y) : KleeneO y := by
  have hx := kleeneO_of_lt_left h
  rcases hx with rfl | hx
  · right; exact h
  · right; exact KleeneLt.trans hx h

lemma kleeneLt_mono_seq {φ : ℕ → ℕ} (hmono : ∀ n, KleeneLt (φ n) (φ (n + 1)))
    {i j : ℕ} (hij : i < j) : KleeneLt (φ i) (φ j) := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
    · exact KleeneLt.trans (ih hlt) (hmono k)
    · exact hmono i

lemma kleeneLt_two_pow_iff {a x : ℕ} (ha : KleeneO a) :
    KleeneLt x (2 ^ a) ↔ x = a ∨ KleeneLt x a := by
  constructor
  · intro h
    have hgen : ∀ u v, KleeneLt u v → ∀ b, KleeneO b → v = 2 ^ b → u = b ∨ KleeneLt u b := by
      intro u v huv
      induction huv with
      | succ_zero =>
        intro b _ hb
        left; exact pow_two_inj hb
      | succ_step h1 =>
        intro b _ hb
        left; exact pow_two_inj hb
      | lim_step_zero _ _ _ _ _ =>
        intro b hb heq
        exact absurd heq.symm (two_pow_ne_three_mul_five_pow (kleeneO_pos hb))
      | lim_step_pos _ _ _ _ _ =>
        intro b hb heq
        exact absurd heq.symm (two_pow_ne_three_mul_five_pow (kleeneO_pos hb))
      | trans h1 h2 _ ih2 =>
        intro b hb heq
        rcases ih2 b hb heq with rfl | h2'
        · right; exact h1
        · right; exact KleeneLt.trans h1 h2'
    exact hgen x (2 ^ a) h a ha rfl
  · rintro (rfl | h)
    · exact kleeneLt_succ ha
    · exact KleeneLt.trans h (kleeneLt_succ ha)

lemma kleeneLt_lim_iff {c x : ℕ} {φ : ℕ → ℕ}
    (heval : ∀ n, (Code.ofNatCode c).eval n = Part.some (φ n))
    (h0 : KleeneO (φ 0)) (hmono : ∀ n, KleeneLt (φ n) (φ (n + 1))) :
    KleeneLt x (3 * 5 ^ c) ↔ ∃ n : ℕ, KleeneLt x (φ n) := by
  constructor
  · intro h
    have hgen : ∀ u v, KleeneLt u v → v = 3 * 5 ^ c → ∃ n : ℕ, KleeneLt u (φ n) := by
      intro u v huv
      induction huv with
      | succ_zero =>
        intro heq
        exact absurd heq (two_pow_ne_three_mul_five_pow (by norm_num))
      | succ_step h1 =>
        intro heq
        exact absurd heq (two_pow_ne_three_mul_five_pow (kleeneLt_pos_right h1))
      | lim_step_zero ψ hψ _ _ n =>
        intro heq
        have hc := three_mul_five_pow_inj heq
        subst hc
        have hψφ : ψ n = φ n := Part.some_injective ((hψ n).symm.trans (heval n))
        exact ⟨n + 1, hψφ ▸ hmono n⟩
      | lim_step_pos ψ hψ _ _ n =>
        intro heq
        have hc := three_mul_five_pow_inj heq
        subst hc
        have hψφ : ψ n = φ n := Part.some_injective ((hψ n).symm.trans (heval n))
        exact ⟨n + 1, hψφ ▸ hmono n⟩
      | trans h1 _ _ ih2 =>
        intro heq
        obtain ⟨n, hn⟩ := ih2 heq
        exact ⟨n, KleeneLt.trans h1 hn⟩
    exact hgen x (3 * 5 ^ c) h rfl
  · rintro ⟨n, hn⟩
    exact KleeneLt.trans hn (kleeneLt_lim φ heval h0 hmono n)

lemma kleeneO_cases {e : ℕ} (he : KleeneO e) :
    e = 1 ∨
    (∃ a : ℕ, KleeneO a ∧ e = 2 ^ a) ∨
    (∃ (c : ℕ) (φ : ℕ → ℕ),
      (∀ n, (Code.ofNatCode c).eval n = Part.some (φ n)) ∧
      KleeneO (φ 0) ∧ (∀ n, KleeneLt (φ n) (φ (n + 1))) ∧ e = 3 * 5 ^ c) := by
  rcases he with rfl | h
  · exact Or.inl rfl
  · right
    have hgen : ∀ u v, KleeneLt u v →
        (∃ a : ℕ, KleeneO a ∧ v = 2 ^ a) ∨
        (∃ (c : ℕ) (φ : ℕ → ℕ),
          (∀ n, (Code.ofNatCode c).eval n = Part.some (φ n)) ∧
          KleeneO (φ 0) ∧ (∀ n, KleeneLt (φ n) (φ (n + 1))) ∧ v = 3 * 5 ^ c) := by
      intro u v huv
      induction huv with
      | succ_zero => exact Or.inl ⟨1, Or.inl rfl, rfl⟩
      | succ_step h1 => exact Or.inl ⟨_, Or.inr h1, rfl⟩
      | lim_step_zero φ hev h0 hm _ => exact Or.inr ⟨_, φ, hev, Or.inl h0, hm, rfl⟩
      | lim_step_pos φ hev h0 hm _ => exact Or.inr ⟨_, φ, hev, Or.inr h0, hm, rfl⟩
      | trans _ _ _ ih2 => exact ih2
    exact hgen 1 e h

lemma acc_kleeneLt_of_lt {x y : ℕ} (h : KleeneLt x y) : Acc KleeneLt x ∧ Acc KleeneLt y := by
  have h1 : Acc KleeneLt 1 := Acc.intro _ fun z hz => absurd rfl (kleeneLt_ne_one hz)
  have hsucc : ∀ a, KleeneO a → Acc KleeneLt a → Acc KleeneLt (2 ^ a) := fun a ha hacc =>
    Acc.intro _ fun z hz => by
      rcases (kleeneLt_two_pow_iff ha).mp hz with rfl | hza
      · exact hacc
      · exact hacc.inv hza
  induction h with
  | succ_zero => exact ⟨h1, hsucc 1 (Or.inl rfl) h1⟩
  | succ_step h1a ih => exact ⟨ih.2, hsucc _ (Or.inr h1a) ih.2⟩
  | lim_step_zero φ hev h0 hm n ih =>
    have hacc_all : ∀ k, Acc KleeneLt (φ k) := fun k => (ih k).1
    refine ⟨hacc_all n, Acc.intro _ fun z hz => ?_⟩
    obtain ⟨k, hk⟩ := (kleeneLt_lim_iff hev (Or.inl h0) hm).mp hz
    exact (hacc_all k).inv hk
  | lim_step_pos φ hev h0 hm n _ ih =>
    have hacc_all : ∀ k, Acc KleeneLt (φ k) := fun k => (ih k).1
    refine ⟨hacc_all n, Acc.intro _ fun z hz => ?_⟩
    obtain ⟨k, hk⟩ := (kleeneLt_lim_iff hev (Or.inr h0) hm).mp hz
    exact (hacc_all k).inv hk
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

lemma wf_kleeneLt : WellFounded KleeneLt := by
  refine ⟨fun b => ?_⟩
  exact Acc.intro _ fun a hab => (acc_kleeneLt_of_lt hab).1

lemma kleeneLt_irrefl (a : ℕ) : ¬ KleeneLt a a := by
  induction a using wf_kleeneLt.induction with
  | h a ih => exact fun h => ih a h h

lemma kleeneLt_linear_below {e : ℕ} (he : KleeneO e) :
    ∀ a b : ℕ, (a = e ∨ KleeneLt a e) → (b = e ∨ KleeneLt b e) →
      a = b ∨ KleeneLt a b ∨ KleeneLt b a := by
  induction e using wf_kleeneLt.induction with
  | h e ih =>
    rcases kleeneO_cases he with rfl | ⟨c, hc, rfl⟩ | ⟨c, φ, hev, h0, hm, rfl⟩
    · intro a b ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · left; rfl
        · exact absurd rfl (kleeneLt_ne_one hb)
      · exact absurd rfl (kleeneLt_ne_one ha)
    · intro a b ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · left; rfl
        · exact Or.inr (Or.inr hb)
      · rcases hb with rfl | hb
        · exact Or.inr (Or.inl ha)
        · exact ih c (kleeneLt_succ hc) hc a b
            ((kleeneLt_two_pow_iff hc).mp ha) ((kleeneLt_two_pow_iff hc).mp hb)
    · intro a b ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · left; rfl
        · exact Or.inr (Or.inr hb)
      · rcases hb with rfl | hb
        · exact Or.inr (Or.inl ha)
        · obtain ⟨n, hn⟩ := (kleeneLt_lim_iff hev h0 hm).mp ha
          obtain ⟨m, hm'⟩ := (kleeneLt_lim_iff hev h0 hm).mp hb
          let k := max n m
          have hnk : a = φ k ∨ KleeneLt a (φ k) := by
            by_cases hle : n = k
            · right; exact hle ▸ hn
            · right
              exact KleeneLt.trans hn
                (kleeneLt_mono_seq hm (lt_of_le_of_ne (le_max_left _ _) hle))
          have hmk : b = φ k ∨ KleeneLt b (φ k) := by
            by_cases hle : m = k
            · right; exact hle ▸ hm'
            · right
              exact KleeneLt.trans hm'
                (kleeneLt_mono_seq hm (lt_of_le_of_ne (le_max_right _ _) hle))
          have hφkO : KleeneO (φ k) := kleeneO_of_lt_left (hm k)
          exact ih (φ k) (kleeneLt_lim φ hev h0 hm k) hφkO a b hnk hmk

/-! ### Part 2: Computability helpers, standard `gStd`, and padded `gPad` -/

lemma partrec_ite {α : Type*} [Primcodable α] {p : α → Prop} [DecidablePred p]
    {f g : α →. ℕ} (hp : Computable (fun a => decide (p a)))
    (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun a => if p a then f a else g a) := by
  have hf' : Nat.Partrec (fun n => Part.bind (Part.ofOption (Encodable.decode (α := α) n)) f) := by
    simpa [Partrec, Part.map_id'] using hf
  have hg' : Nat.Partrec (fun n => Part.bind (Part.ofOption (Encodable.decode (α := α) n)) g) := by
    simpa [Partrec, Part.map_id'] using hg
  obtain ⟨cf, hcf⟩ := Code.exists_code.mp hf'
  obtain ⟨cg, hcg⟩ := Code.exists_code.mp hg'
  refine (Code.eval_part.comp
    (Computable.cond hp (Computable.const cf) (Computable.const cg))
    Computable.encode).of_eq fun a => ?_
  by_cases h : p a
  · simp [h, hcf, Encodable.encodek]
    exact Part.bind_some a f
  · simp [h, hcg, Encodable.encodek]
    exact Part.bind_some a g

lemma partrec_ite_prim {α : Type*} [Primcodable α] {p : α → Prop} [DecidablePred p]
    {f g : α →. ℕ} (hp : PrimrecPred p) (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun a => if p a then f a else g a) :=
  partrec_ite (Primrec.ite hp (Primrec.const true) (Primrec.const false)).to_comp hf hg

lemma primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have h := Primrec.nat_rec' (α := ℕ × ℕ) Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂
  refine h.to₂.of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ k ih =>
    change (k + 1).rec 1 (fun _ acc => acc * a) = a ^ (k + 1)
    rw [pow_succ, ← ih]

/-- Primitive recursive decoder extracting `a` from `2 ^ a`. -/
def decodePow2 (e : ℕ) : ℕ :=
  e.rec 0 (fun k ih => if 2 ^ k = e then k else ih)

lemma primrec_decodePow2 : Primrec decodePow2 := by
  unfold decodePow2
  have hstep : Primrec (fun q : ℕ × ℕ × ℕ => if 2 ^ q.2.1 = q.1 then q.2.1 else q.2.2) :=
    Primrec.ite
      (Primrec.eq.comp (primrec_nat_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
        Primrec.fst)
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_rec' (α := ℕ) Primrec.id (Primrec.const 0) hstep.to₂).of_eq fun _ => rfl

lemma decodePow2_spec (a : ℕ) : decodePow2 (2 ^ a) = a := by
  have hgen : ∀ n, n.rec 0 (fun k ih => if 2 ^ k = 2 ^ a then k else ih) =
      if a < n then a else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      by_cases hm : m = a
      · subst hm; simp
      · have hne : 2 ^ m ≠ 2 ^ a := fun h => hm (pow_two_inj h)
        change (if 2 ^ m = 2 ^ a then m else _) = _
        rw [if_neg hne, ih]
        by_cases hlt : a < m
        · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
        · rw [if_neg hlt, if_neg (by omega)]
  have hlt : a < 2 ^ a := Nat.lt_two_pow_self
  simpa [decodePow2, hlt] using hgen (2 ^ a)

/-- Primitive recursive decoder extracting `c` from `3 * 5 ^ c`. -/
def decodeLim (e : ℕ) : ℕ :=
  e.rec 0 (fun k ih => if 3 * 5 ^ k = e then k else ih)

lemma primrec_decodeLim : Primrec decodeLim := by
  unfold decodeLim
  have hstep : Primrec (fun q : ℕ × ℕ × ℕ => if 3 * 5 ^ q.2.1 = q.1 then q.2.1 else q.2.2) :=
    Primrec.ite
      (Primrec.eq.comp
        (Primrec.nat_mul.comp (Primrec.const 3)
          (primrec_nat_pow.comp (Primrec.const 5) (Primrec.fst.comp Primrec.snd)))
        Primrec.fst)
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_rec' (α := ℕ) Primrec.id (Primrec.const 0) hstep.to₂).of_eq fun _ => rfl

lemma decodeLim_spec (c : ℕ) : decodeLim (3 * 5 ^ c) = c := by
  have hgen : ∀ n, n.rec 0 (fun k ih => if 3 * 5 ^ k = 3 * 5 ^ c then k else ih) =
      if c < n then c else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      by_cases hm : m = c
      · subst hm; simp
      · have hne : 3 * 5 ^ m ≠ 3 * 5 ^ c := fun h => hm (three_mul_five_pow_inj h)
        change (if 3 * 5 ^ m = 3 * 5 ^ c then m else _) = _
        rw [if_neg hne, ih]
        by_cases hlt : c < m
        · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
        · rw [if_neg hlt, if_neg (by omega)]
  have hlt : c < 3 * 5 ^ c := by
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 2 ^ c ≤ 5 ^ c := Nat.pow_le_pow_left (by norm_num) c
    omega
  simpa [decodeLim, hlt] using hgen (3 * 5 ^ c)

/-- Recursive step for the standard predecessor enumeration of Kleene's `𝒪`. -/
def gStdStep (self : Code) (p : ℕ) : Part ℕ :=
  let e := p.unpair.1
  let n := p.unpair.2
  if e = 2 then Part.some 1
  else if e % 2 = 0 then
    let a := decodePow2 e
    if n = 0 then Part.some a else self.eval (Nat.pair a (n - 1))
  else
    let c := decodeLim e
    if n % 2 = 0 then (Code.ofNatCode c).eval (n / 2)
    else
      let k := n / 2
      ((Code.ofNatCode c).eval (k.unpair.1 + 1)).bind fun x =>
        self.eval (Nat.pair x k.unpair.2)

lemma partrec₂_gStdStep : Partrec₂ gStdStep := by
  unfold gStdStep
  have he : Computable (fun q : Code × ℕ => q.2.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to_comp
  have hn : Computable (fun q : Code × ℕ => q.2.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to_comp
  have ha : Computable (fun q : Code × ℕ => decodePow2 q.2.unpair.1) :=
    (primrec_decodePow2.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).to_comp
  have hc : Computable (fun q : Code × ℕ => Code.ofNatCode (decodeLim q.2.unpair.1)) :=
    ((Primrec.ofNat Code).comp
      (primrec_decodeLim.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).to_comp
  have hdiv2 : Computable (fun q : Code × ℕ => q.2.unpair.2 / 2) :=
    (Primrec.nat_div.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.const 2)).to_comp
  have hbranch2 : Partrec (fun q : Code × ℕ =>
      if q.2.unpair.2 = 0 then Part.some (decodePow2 q.2.unpair.1)
      else q.1.eval (Nat.pair (decodePow2 q.2.unpair.1) (q.2.unpair.2 - 1))) := by
    refine partrec_ite_prim
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
        (Primrec.const 0))
      ha.partrec ?_
    exact Code.eval_part.comp Computable.fst
      (Primrec₂.natPair.to_comp.comp ha (Primrec.nat_sub.to_comp.comp hn (Computable.const 1)))
  have hbranch3 : Partrec (fun q : Code × ℕ =>
      if q.2.unpair.2 % 2 = 0 then (Code.ofNatCode (decodeLim q.2.unpair.1)).eval (q.2.unpair.2 / 2)
      else ((Code.ofNatCode (decodeLim q.2.unpair.1)).eval ((q.2.unpair.2 / 2).unpair.1 + 1)).bind
        fun x => q.1.eval (Nat.pair x (q.2.unpair.2 / 2).unpair.2)) := by
    refine partrec_ite_prim
      (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
          (Primrec.const 2))
        (Primrec.const 0))
      (Code.eval_part.comp hc hdiv2) ?_
    refine Partrec.bind
      (Code.eval_part.comp hc
        (Computable.succ.comp (Computable.fst.comp (Computable.unpair.comp hdiv2))))
      ?_
    exact (Code.eval_part.comp (Computable.fst.comp Computable.fst)
      (Primrec₂.natPair.to_comp.comp Computable.snd
        (Computable.snd.comp (Computable.unpair.comp (hdiv2.comp Computable.fst))))).to₂
  show Partrec (fun q : Code × ℕ =>
    if q.2.unpair.1 = 2 then Part.some 1
    else if q.2.unpair.1 % 2 = 0 then
      if q.2.unpair.2 = 0 then Part.some (decodePow2 q.2.unpair.1)
      else q.1.eval (Nat.pair (decodePow2 q.2.unpair.1) (q.2.unpair.2 - 1))
    else
      if q.2.unpair.2 % 2 = 0 then (Code.ofNatCode (decodeLim q.2.unpair.1)).eval (q.2.unpair.2 / 2)
      else ((Code.ofNatCode (decodeLim q.2.unpair.1)).eval ((q.2.unpair.2 / 2).unpair.1 + 1)).bind
        fun x => q.1.eval (Nat.pair x (q.2.unpair.2 / 2).unpair.2))
  refine partrec_ite_prim
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.const 2))
    (Computable.const 1).partrec ?_
  exact partrec_ite_prim
    (Primrec.eq.comp
      (Primrec.nat_mod.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 0))
    hbranch2 hbranch3

/-- Fixed-point code for the standard predecessor enumeration `gStd`. -/
noncomputable def gStdCode : Code :=
  (Code.fixed_point₂ partrec₂_gStdStep).choose

lemma gStdCode_spec : gStdCode.eval = gStdStep gStdCode :=
  (Code.fixed_point₂ partrec₂_gStdStep).choose_spec

/-- The standard uniformly computable predecessor enumeration of Kleene's `𝒪`. -/
noncomputable def gStd (e n : ℕ) : Part ℕ :=
  gStdCode.eval (Nat.pair e n)

lemma partrec₂_gStd : Partrec₂ gStd :=
  (Code.eval_part.comp (Computable.const gStdCode) Primrec₂.natPair.to_comp).to₂

lemma gStd_two (n : ℕ) : gStd 2 n = Part.some 1 := by
  unfold gStd
  rw [gStdCode_spec]
  simp [gStdStep]

lemma gStd_succ_zero {a : ℕ} (ha : 1 < a) : gStd (2 ^ a) 0 = Part.some a := by
  have hne2 : 2 ^ a ≠ 2 := fun h => by
    have := pow_two_inj (h.trans (pow_one 2).symm); omega
  have hmod : 2 ^ a % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  unfold gStd
  rw [gStdCode_spec]
  simp [gStdStep, hne2, hmod, decodePow2_spec]

lemma gStd_succ_succ {a : ℕ} (ha : 1 < a) (n : ℕ) : gStd (2 ^ a) (n + 1) = gStd a n := by
  have hne2 : 2 ^ a ≠ 2 := fun h => by
    have := pow_two_inj (h.trans (pow_one 2).symm); omega
  have hmod : 2 ^ a % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  conv_lhs => unfold gStd; rw [gStdCode_spec]
  simp [gStdStep, hne2, hmod, decodePow2_spec, gStd]

lemma gStd_lim_even (c k : ℕ) : gStd (3 * 5 ^ c) (2 * k) = (Code.ofNatCode c).eval k := by
  have hmod : (3 * 5 ^ c) % 2 = 1 := by rw [Nat.mul_mod, Nat.pow_mod]; norm_num
  have hne2 : 3 * 5 ^ c ≠ 2 := by omega
  have hk2 : (2 * k) % 2 = 0 := by omega
  have hkdiv : (2 * k) / 2 = k := by omega
  unfold gStd
  rw [gStdCode_spec]
  simp [gStdStep, hne2, hmod, decodeLim_spec, hk2, hkdiv]

lemma gStd_lim_odd (c k : ℕ) :
    gStd (3 * 5 ^ c) (2 * k + 1) =
      ((Code.ofNatCode c).eval (k.unpair.1 + 1)).bind fun x => gStd x k.unpair.2 := by
  have hmod : (3 * 5 ^ c) % 2 = 1 := by rw [Nat.mul_mod, Nat.pow_mod]; norm_num
  have hne2 : 3 * 5 ^ c ≠ 2 := by omega
  have hk2 : (2 * k + 1) % 2 = 1 := by omega
  have hkdiv : (2 * k + 1) / 2 = k := by omega
  conv_lhs => unfold gStd; rw [gStdCode_spec]
  simp [gStdStep, hne2, hmod, decodeLim_spec, hk2, hkdiv, gStd]

lemma isUniformPredEnum_gStd : IsUniformPredEnum gStd := by
  refine ⟨partrec₂_gStd, ?_⟩
  intro e he hne1
  induction e using wf_kleeneLt.induction with
  | h e ih =>
    rcases kleeneO_cases he with rfl | ⟨a, ha, rfl⟩ | ⟨c, φ, hev, h0, hm, rfl⟩
    · exact absurd rfl hne1
    · by_cases ha1 : a = 1
      · subst ha1
        refine ⟨fun n => by rw [pow_one, gStd_two]; exact trivial, fun x => ?_⟩
        rw [kleeneLt_two_pow_iff (Or.inl rfl)]
        constructor
        · rintro (rfl | hx1)
          · exact ⟨0, by rw [pow_one, gStd_two]⟩
          · exact absurd rfl (kleeneLt_ne_one hx1)
        · rintro ⟨n, hn⟩
          rw [pow_one, gStd_two] at hn
          exact Or.inl (Part.some_injective hn).symm
      · have ha_gt : 1 < a := by
          have := kleeneO_pos ha; omega
        obtain ⟨hdom_a, hspec_a⟩ := ih a (kleeneLt_succ ha) ha ha1
        refine ⟨fun n => ?_, fun x => ?_⟩
        · cases n with
          | zero => rw [gStd_succ_zero ha_gt]; exact trivial
          | succ m => rw [gStd_succ_succ ha_gt]; exact hdom_a m
        · rw [kleeneLt_two_pow_iff ha]
          constructor
          · rintro (rfl | hxa)
            · exact ⟨0, gStd_succ_zero ha_gt⟩
            · obtain ⟨m, hm'⟩ := (hspec_a x).mp hxa
              exact ⟨m + 1, by rw [gStd_succ_succ ha_gt, hm']⟩
          · rintro ⟨n, hn⟩
            cases n with
            | zero =>
              rw [gStd_succ_zero ha_gt] at hn
              exact Or.inl (Part.some_injective hn).symm
            | succ m =>
              rw [gStd_succ_succ ha_gt] at hn
              exact Or.inr ((hspec_a x).mpr ⟨m, hn⟩)
    · have hφ_O : ∀ k, KleeneO (φ k) := fun k => kleeneO_of_lt_left (hm k)
      have hφ_ne1 : ∀ k, φ (k + 1) ≠ 1 := fun k => kleeneLt_ne_one (hm k)
      have hih : ∀ k, (∀ m, (gStd (φ (k + 1)) m).Dom) ∧
          (∀ x, KleeneLt x (φ (k + 1)) ↔ ∃ m, gStd (φ (k + 1)) m = Part.some x) := fun k =>
        ih (φ (k + 1)) (kleeneLt_lim φ hev h0 hm (k + 1)) (hφ_O (k + 1)) (hφ_ne1 k)
      refine ⟨fun n => ?_, fun x => ?_⟩
      · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [show k + k = 2 * k by omega, gStd_lim_even, hev k]; exact trivial
        · rw [gStd_lim_odd, hev (k.unpair.1 + 1), Part.bind_some]
          exact (hih k.unpair.1).1 k.unpair.2
      · rw [kleeneLt_lim_iff hev h0 hm]
        constructor
        · rintro ⟨k, hk⟩
          have hk' : KleeneLt x (φ (k + 1)) := KleeneLt.trans hk (hm k)
          obtain ⟨m, hm'⟩ := ((hih k).2 x).mp hk'
          refine ⟨2 * Nat.pair k m + 1, ?_⟩
          rw [gStd_lim_odd, Nat.unpair_pair, hev (k + 1), Part.bind_some, hm']
        · rintro ⟨n, hn⟩
          rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [show k + k = 2 * k by omega, gStd_lim_even, hev k] at hn
            have hx : x = φ k := (Part.some_injective hn).symm
            exact ⟨k + 1, hx ▸ hm k⟩
          · rw [gStd_lim_odd, hev (k.unpair.1 + 1), Part.bind_some] at hn
            exact ⟨k.unpair.1 + 1, ((hih k.unpair.1).2 x).mpr ⟨k.unpair.2, hn⟩⟩

/-- Adversarial zero-padded predecessor enumeration `gPad`. -/
noncomputable def gPad (e n : ℕ) : Part ℕ :=
  if n < e then Part.some 1 else gStd e (n - e)

lemma isUniformPredEnum_gPad : IsUniformPredEnum gPad := by
  refine ⟨?_, ?_⟩
  · show Partrec (fun p : ℕ × ℕ => gPad p.1 p.2)
    unfold gPad
    refine partrec_ite_prim
      (Primrec.nat_lt.comp Primrec.snd Primrec.fst)
      (Computable.const 1).partrec ?_
    exact partrec₂_gStd.comp Computable.fst
      (Primrec.nat_sub.to_comp.comp Computable.snd Computable.fst)
  · intro e he hne1
    obtain ⟨hdom, hspec⟩ := isUniformPredEnum_gStd.2 e he hne1
    have h1lt : KleeneLt 1 e := he.resolve_left hne1
    refine ⟨fun n => ?_, fun x => ?_⟩
    · unfold gPad
      by_cases hlt : n < e
      · rw [if_pos hlt]; exact trivial
      · rw [if_neg hlt]; exact hdom (n - e)
    · constructor
      · intro hxe
        obtain ⟨m, hm⟩ := (hspec x).mp hxe
        refine ⟨m + e, ?_⟩
        unfold gPad
        rw [if_neg (by omega), show m + e - e = m by omega, hm]
      · rintro ⟨n, hn⟩
        unfold gPad at hn
        by_cases hlt : n < e
        · rw [if_pos hlt] at hn
          have hx : x = 1 := (Part.some_injective hn).symm
          exact hx ▸ h1lt
        · rw [if_neg hlt] at hn
          exact (hspec x).mpr ⟨n - e, hn⟩

/-! ### Part 3: Proof of Conjunct 2 (refutation for `gPad`) -/

theorem conjunct2 :
    ∃ g : ℕ → ℕ →. ℕ,
      IsUniformPredEnum g ∧
      ∀ (h : (ℕ → Baire) → Baire) (H : ℕ → Baire) (P : Set ℕ),
        IsComputableDiag h → IsHStar g h H → IsPath P →
        ¬ ∀ r : Baire, Computable r → ∃ e : ℕ, e ∈ P ∧ H e = r := by
  refine ⟨gPad, isUniformPredEnum_gPad, ?_⟩
  intro h H P hdiag hH hP hsurj
  obtain ⟨⟨assoc, _, htot, hcons⟩, _⟩ := hdiag
  let R0 : ℕ → Baire := fun _ _ => 0
  obtain ⟨N, hN⟩ := htot R0 0
  have hconst : ∀ e : ℕ, KleeneO e → e ≠ 1 → N ≤ e → H e 0 = h R0 0 := by
    intro e he hne1 hNe
    obtain ⟨ge, hge, hHe⟩ := hH.2 e he hne1
    have hpref : bairePrefix (fun n => H (ge n)) N = bairePrefix R0 N := by
      unfold bairePrefix
      refine List.map_congr_left fun m hm => ?_
      have hmN : m < N := List.mem_range.mp hm
      have hfst : (Nat.unpair m).1 < e :=
        lt_of_le_of_lt (Nat.unpair_left_le m) (lt_of_lt_of_le hmN hNe)
      have hge1 : ge (Nat.unpair m).1 = 1 := by
        have := hge (Nat.unpair m).1
        unfold gPad at this
        rw [if_pos hfst] at this
        exact (Part.some_injective this).symm
      dsimp only
      rw [hge1, hH.1]
    have heq := hcons (fun n => H (ge n)) 0 N (h R0 0) (by rw [hpref]; exact hN)
    rw [hHe]
    exact heq.symm
  let M : ℕ := 1 + max (h R0 0) ((Finset.range N).sup (fun e => H e 0))
  obtain ⟨e, heP, hHe⟩ := hsurj (fun _ => M) (Computable.const M)
  have heO : KleeneO e := hP.1 e heP
  have hlt : H e 0 < M := by
    by_cases h1 : e = 1
    · rw [h1, hH.1]; dsimp only; omega
    · by_cases hltN : e < N
      · have hle : H e 0 ≤ (Finset.range N).sup (fun x => H x 0) :=
          Finset.le_sup (f := fun x => H x 0) (Finset.mem_range.mpr hltN)
        omega
      · rw [hconst e heO h1 (Nat.le_of_not_lt hltN)]
        omega
  have heqM : H e 0 = M := congrFun hHe 0
  omega

/-! ### Part 4: Computable diagonalization functional `hFun` and effective transfinite recursion -/

def valOf (r : ℕ → Baire) (k : ℕ) : ℕ :=
  (Nat.unpair (r (2 * (k + 1)) 0 - r (2 * k) 0 - 3)).1

def witOf (r : ℕ → Baire) (k : ℕ) : ℕ :=
  (Nat.unpair (r (2 * (k + 1)) 0 - r (2 * k) 0 - 3)).2

def stepOk (r : ℕ → Baire) (i : ℕ) : Bool :=
  decide (r 0 0 < r 1 0 ∧ r 2 0 = r 1 0 + 1 ∧ r (2 * i) 0 + 3 ≤ r (2 * (i + 1)) 0) &&
    decide (∃ m < witOf r i + 1, r i m ≠ valOf r m)

def firstFail (r : ℕ → Baire) : ℕ → Option ℕ
  | 0 => none
  | m + 1 =>
    match firstFail r m with
    | some k0 => some k0
    | none => if stepOk r m then none else some m

def hFun (r : ℕ → Baire) (k : ℕ) : ℕ :=
  match firstFail r (k + 1) with
  | none => valOf r k
  | some k0 =>
    if k = 0 then max (max (r 0 0) (r 1 0)) (r 2 0) + 1
    else r (k - k0 - (if k0 = 0 then 1 else 0)) k + 1

lemma firstFail_eq_none_iff (r : ℕ → Baire) (n : ℕ) :
    firstFail r n = none ↔ ∀ i < n, stepOk r i = true := by
  induction n with
  | zero => simp [firstFail]
  | succ m ih =>
    simp only [firstFail]
    cases h : firstFail r m with
    | some k0 =>
      simp only [reduceCtorEq, false_iff, not_forall]
      have hne : ¬ ∀ i < m, stepOk r i = true := by rw [← ih, h]; simp
      push Not at hne
      obtain ⟨i, him, hi⟩ := hne
      exact ⟨i, Nat.lt_succ_of_lt him, hi⟩
    | none =>
      have hall := ih.mp h
      by_cases hm : stepOk r m = true
      · simp only [hm, ite_true, true_iff]
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hall i hlt
        · exact hm
      · simp only [hm, ite_false, reduceCtorEq, false_iff, not_forall]
        exact ⟨m, Nat.lt_succ_self m, hm⟩

lemma firstFail_eq_some_spec (r : ℕ → Baire) {n k0 : ℕ} (h : firstFail r n = some k0) :
    k0 < n ∧ stepOk r k0 = false ∧ ∀ i < k0, stepOk r i = true := by
  induction n with
  | zero => simp [firstFail] at h
  | succ m ih =>
    simp only [firstFail] at h
    cases hm : firstFail r m with
    | some j =>
      rw [hm] at h
      have hj := Option.some.inj h
      subst hj
      obtain ⟨h1, h2, h3⟩ := ih hm
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    | none =>
      rw [hm] at h
      by_cases hok : stepOk r m = true
      · rw [if_pos hok] at h; cases h
      · rw [if_neg hok] at h
        have hmk := Option.some.inj h
        subst hmk
        exact ⟨Nat.lt_succ_self m, Bool.eq_false_iff.mpr hok, (firstFail_eq_none_iff r m).mp hm⟩

lemma firstFail_eq_some_of_le (r : ℕ → Baire) {k0 n : ℕ}
    (hk0 : stepOk r k0 = false) (hmin : ∀ i < k0, stepOk r i = true) (hle : k0 < n) :
    firstFail r n = some k0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [firstFail]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hle with hlt | rfl
    · rw [ih hlt]
    · rw [(firstFail_eq_none_iff r k0).mpr hmin, hk0]; rfl

lemma hFun_isDiag : ∀ (r : ℕ → Baire) (i : ℕ), hFun r ≠ r i := by
  intro r i heq
  by_cases hall : ∀ k, stepOk r k = true
  · have hval : ∀ m, hFun r m = valOf r m := fun m => by
      unfold hFun
      rw [(firstFail_eq_none_iff r (m + 1)).mpr (fun j _ => hall j)]
    have hsi := hall i
    simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hsi
    obtain ⟨m, _, hne⟩ := hsi.2
    exact hne (by rw [← heq, hval m])
  · push Not at hall
    classical
    let k0 := Nat.find hall
    have hk0 : stepOk r k0 = false := Bool.eq_false_iff.mpr (Nat.find_spec hall)
    have hmin : ∀ j < k0, stepOk r j = true := fun j hj =>
      of_not_not (Nat.find_min hall hj)
    by_cases hz : k0 = 0
    · rw [hz] at hk0 hmin
      have hff : firstFail r (i + 1 + 1) = some 0 :=
        firstFail_eq_some_of_le r hk0 hmin (by omega)
      have hstep : hFun r (i + 1) = r i (i + 1) + 1 := by
        unfold hFun
        rw [hff]
        simp
      have := congrFun heq (i + 1)
      omega
    · have hff : firstFail r (k0 + i + 1) = some k0 :=
        firstFail_eq_some_of_le r hk0 hmin (by omega)
      have hstep : hFun r (k0 + i) = r i (k0 + i) + 1 := by
        unfold hFun
        rw [hff]
        dsimp only
        rw [if_neg (by omega), if_neg hz, show k0 + i - k0 - 0 = i by omega]
      have := congrFun heq (k0 + i)
      omega

/-- Associate lookup into a finite prefix list `L`. -/
def getAt (L : List ℕ) (i m : ℕ) : Option ℕ :=
  L[Nat.pair i m]?

lemma getAt_bairePrefix_of_lt (r : ℕ → Baire) {N i m : ℕ} (h : Nat.pair i m < N) :
    getAt (bairePrefix r N) i m = some (r i m) := by
  simp [getAt, bairePrefix, h]

lemma getAt_bairePrefix_eq_some (r : ℕ → Baire) {N i m v : ℕ}
    (h : getAt (bairePrefix r N) i m = some v) : v = r i m := by
  unfold getAt bairePrefix at h
  by_cases hlt : Nat.pair i m < N
  · simp [hlt] at h; exact h.symm
  · simp [hlt] at h

def getAtD (L : List ℕ) (i m : ℕ) : ℕ :=
  (getAt L i m).getD 0

lemma getAtD_bairePrefix_of_lt (r : ℕ → Baire) {N i m : ℕ} (h : Nat.pair i m < N) :
    getAtD (bairePrefix r N) i m = r i m := by
  simp [getAtD, getAt_bairePrefix_of_lt r h]

lemma length_bairePrefix (r : ℕ → Baire) (N : ℕ) : (bairePrefix r N).length = N := by
  simp [bairePrefix]

def valOfL (L : List ℕ) (m : ℕ) : Option ℕ :=
  (getAt L (2 * m) 0).bind fun a =>
  (getAt L (2 * (m + 1)) 0).map fun b =>
    (Nat.unpair (b - a - 3)).1

def existsDiffL (L : List ℕ) (i : ℕ) : ℕ → Option Bool
  | 0 => some false
  | m + 1 =>
    (existsDiffL L i m).bind fun prev =>
    (getAt L i m).bind fun rim =>
    (valOfL L m).map fun vm =>
      prev || decide (rim ≠ vm)

def stepOkL (L : List ℕ) (i : ℕ) : Option Bool :=
  let r00 := getAtD L 0 0
  let r10 := getAtD L 1 0
  let r20 := getAtD L 2 0
  let a := getAtD L (2 * i) 0
  let b := getAtD L (2 * (i + 1)) 0
  let bound := max (max (Nat.pair 0 0) (Nat.pair 1 0))
    (max (Nat.pair 2 0) (max (Nat.pair (2 * i) 0) (Nat.pair (2 * (i + 1)) 0)))
  if bound < L.length then
    (existsDiffL L i ((Nat.unpair (b - a - 3)).2 + 1)).map fun ex =>
      decide (r00 < r10 ∧ r20 = r10 + 1 ∧ a + 3 ≤ b) && ex
  else none

def firstFailL (L : List ℕ) : ℕ → Option (Option ℕ)
  | 0 => some none
  | m + 1 =>
    (firstFailL L m).bind fun prev =>
    (stepOkL L m).map fun ok =>
      match prev with
      | some k0 => some k0
      | none => if ok then none else some m

def assocH (k : ℕ) (L : List ℕ) : Option ℕ :=
  (firstFailL L (k + 1)).bind fun optFail =>
    match optFail with
    | none => valOfL L k
    | some k0 =>
      if k = 0 then
        if max (Nat.pair 0 0) (max (Nat.pair 1 0) (Nat.pair 2 0)) < L.length then
          some (max (max (getAtD L 0 0) (getAtD L 1 0)) (getAtD L 2 0) + 1)
        else none
      else
        (getAt L (k - k0 - (if k0 = 0 then 1 else 0)) k).map (· + 1)

lemma primrec_getAt : Primrec (fun p : (List ℕ × ℕ) × ℕ => getAt p.1.1 p.1.2 p.2) :=
  Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
    (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

lemma primrec_getAtD : Primrec (fun p : (List ℕ × ℕ) × ℕ => getAtD p.1.1 p.1.2 p.2) :=
  Primrec.option_getD.comp primrec_getAt (Primrec.const 0)

lemma primrec_valOfL : Primrec₂ valOfL := by
  show Primrec (fun p : List ℕ × ℕ => valOfL p.1 p.2)
  unfold valOfL
  have hL0 : Primrec (fun p : List ℕ × ℕ => p.1) := Primrec.fst
  have hm0 : Primrec (fun p : List ℕ × ℕ => p.2) := Primrec.snd
  refine Primrec.option_bind
    (primrec_getAt.comp ((hL0.pair (Primrec.nat_mul.comp (Primrec.const 2) hm0)).pair
      (Primrec.const 0))) ?_
  show Primrec (fun q : (List ℕ × ℕ) × ℕ => _)
  have hL1 := hL0.comp (Primrec.fst (β := ℕ))
  have hm1 := hm0.comp (Primrec.fst (β := ℕ))
  refine Primrec.option_map
    (primrec_getAt.comp ((hL1.pair (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp hm1))).pair (Primrec.const 0))) ?_
  show Primrec (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => _)
  exact Primrec.fst.comp (Primrec.unpair.comp
    (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
      (Primrec.const 3)))

lemma primrec_existsDiffL : Primrec (fun p : (List ℕ × ℕ) × ℕ => existsDiffL p.1.1 p.1.2 p.2) := by
  have hstep : Primrec (fun q : ((List ℕ × ℕ) × ℕ) × ℕ × Option Bool =>
      q.2.2.bind fun prev => (getAt q.1.1.1 q.1.1.2 q.2.1).bind fun rim =>
        (valOfL q.1.1.1 q.2.1).map fun vm => prev || decide (rim ≠ vm)) := by
    have hL0 : Primrec (fun q : ((List ℕ × ℕ) × ℕ) × ℕ × Option Bool => q.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hi0 : Primrec (fun q : ((List ℕ × ℕ) × ℕ) × ℕ × Option Bool => q.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hm0 : Primrec (fun q : ((List ℕ × ℕ) × ℕ) × ℕ × Option Bool => q.2.1) :=
      Primrec.fst.comp Primrec.snd
    refine Primrec.option_bind (Primrec.snd.comp Primrec.snd) ?_
    show Primrec (fun q : (((List ℕ × ℕ) × ℕ) × ℕ × Option Bool) × Bool => _)
    have hL1 := hL0.comp (Primrec.fst (β := Bool))
    have hi1 := hi0.comp (Primrec.fst (β := Bool))
    have hm1 := hm0.comp (Primrec.fst (β := Bool))
    have hprev1 : Primrec (fun q : (((List ℕ × ℕ) × ℕ) × ℕ × Option Bool) × Bool => q.2) :=
      Primrec.snd
    refine Primrec.option_bind (primrec_getAt.comp ((hL1.pair hi1).pair hm1)) ?_
    show Primrec (fun q : ((((List ℕ × ℕ) × ℕ) × ℕ × Option Bool) × Bool) × ℕ => _)
    have hL2 := hL1.comp (Primrec.fst (β := ℕ))
    have hm2 := hm1.comp (Primrec.fst (β := ℕ))
    have hprev2 := hprev1.comp (Primrec.fst (β := ℕ))
    have hrim2 : Primrec (fun q : ((((List ℕ × ℕ) × ℕ) × ℕ × Option Bool) × Bool) × ℕ => q.2) :=
      Primrec.snd
    refine Primrec.option_map (primrec_valOfL.comp hL2 hm2) ?_
    show Primrec (fun q : (((((List ℕ × ℕ) × ℕ) × ℕ × Option Bool) × Bool) × ℕ) × ℕ => _)
    have hprev3 := hprev2.comp (Primrec.fst (β := ℕ))
    have hrim3 := hrim2.comp (Primrec.fst (β := ℕ))
    have hneq := Primrec.ite (Primrec.eq.comp hrim3 Primrec.snd)
      (Primrec.const false) (Primrec.const true)
    exact (Primrec.cond hprev3 (Primrec.const true) hneq).of_eq fun q => by
      rcases q with ⟨⟨⟨_, prev⟩, rim⟩, vm⟩
      cases prev <;> by_cases h : rim = vm <;> simp [h]
  refine (Primrec.nat_rec' (α := (List ℕ × ℕ) × ℕ)
    Primrec.snd (Primrec.const (some false)) hstep.to₂).of_eq fun p => ?_
  rcases p with ⟨⟨L, i⟩, n⟩
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [existsDiffL]
    rw [← ih]

lemma primrec_stepOkL : Primrec₂ stepOkL := by
  show Primrec (fun p : List ℕ × ℕ => stepOkL p.1 p.2)
  unfold stepOkL
  have hL : Primrec (fun p : List ℕ × ℕ => p.1) := Primrec.fst
  have hi : Primrec (fun p : List ℕ × ℕ => p.2) := Primrec.snd
  have hr00 : Primrec (fun p : List ℕ × ℕ => getAtD p.1 0 0) :=
    primrec_getAtD.comp ((hL.pair (Primrec.const 0)).pair (Primrec.const 0))
  have hr10 : Primrec (fun p : List ℕ × ℕ => getAtD p.1 1 0) :=
    primrec_getAtD.comp ((hL.pair (Primrec.const 1)).pair (Primrec.const 0))
  have hr20 : Primrec (fun p : List ℕ × ℕ => getAtD p.1 2 0) :=
    primrec_getAtD.comp ((hL.pair (Primrec.const 2)).pair (Primrec.const 0))
  have ha : Primrec (fun p : List ℕ × ℕ => getAtD p.1 (2 * p.2) 0) :=
    primrec_getAtD.comp
      ((hL.pair (Primrec.nat_mul.comp (Primrec.const 2) hi)).pair (Primrec.const 0))
  have hb : Primrec (fun p : List ℕ × ℕ => getAtD p.1 (2 * (p.2 + 1)) 0) :=
    primrec_getAtD.comp
      ((hL.pair (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hi))).pair
        (Primrec.const 0))
  have hbound : Primrec (fun p : List ℕ × ℕ =>
      max (max (Nat.pair 0 0) (Nat.pair 1 0))
        (max (Nat.pair 2 0) (max (Nat.pair (2 * p.2) 0) (Nat.pair (2 * (p.2 + 1)) 0)))) :=
    Primrec.nat_max.comp (Primrec.const (max (Nat.pair 0 0) (Nat.pair 1 0)))
      (Primrec.nat_max.comp (Primrec.const (Nat.pair 2 0))
        (Primrec.nat_max.comp
          (Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2) hi) (Primrec.const 0))
          (Primrec₂.natPair.comp
            (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hi)) (Primrec.const 0))))
  refine Primrec.ite (Primrec.nat_lt.comp hbound (Primrec.list_length.comp hL)) ?_
    (Primrec.const none)
  refine Primrec.option_map
    (primrec_existsDiffL.comp ((hL.pair hi).pair
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp hb ha) (Primrec.const 3))))))) ?_
  show Primrec (fun q : (List ℕ × ℕ) × Bool => _)
  have hr00' := hr00.comp (Primrec.fst (β := Bool))
  have hr10' := hr10.comp (Primrec.fst (β := Bool))
  have hr20' := hr20.comp (Primrec.fst (β := Bool))
  have ha' := ha.comp (Primrec.fst (β := Bool))
  have hb' := hb.comp (Primrec.fst (β := Bool))
  have hpred := PrimrecPred.and (Primrec.nat_lt.comp hr00' hr10')
    (PrimrecPred.and (Primrec.eq.comp hr20' (Primrec.succ.comp hr10'))
      (Primrec.nat_le.comp (Primrec.nat_add.comp ha' (Primrec.const 3)) hb'))
  exact (Primrec.ite hpred Primrec.snd (Primrec.const false)).of_eq fun q => by
    rcases q with ⟨⟨L, i⟩, ex⟩
    by_cases h : getAtD L 0 0 < getAtD L 1 0 ∧ getAtD L 2 0 = getAtD L 1 0 + 1 ∧
        getAtD L (2 * i) 0 + 3 ≤ getAtD L (2 * (i + 1)) 0 <;> simp [h]

lemma primrec_firstFailL : Primrec₂ firstFailL := by
  show Primrec (fun p : List ℕ × ℕ => firstFailL p.1 p.2)
  have hstep : Primrec (fun q : (List ℕ × ℕ) × ℕ × Option (Option ℕ) =>
      q.2.2.bind fun prev => (stepOkL q.1.1 q.2.1).map fun ok =>
        match prev with | some k0 => some k0 | none => if ok then none else some q.2.1) := by
    have hL0 : Primrec (fun q : (List ℕ × ℕ) × ℕ × Option (Option ℕ) => q.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hm0 : Primrec (fun q : (List ℕ × ℕ) × ℕ × Option (Option ℕ) => q.2.1) :=
      Primrec.fst.comp Primrec.snd
    refine Primrec.option_bind (Primrec.snd.comp Primrec.snd) ?_
    show Primrec (fun q : ((List ℕ × ℕ) × ℕ × Option (Option ℕ)) × Option ℕ => _)
    have hL1 := hL0.comp (Primrec.fst (β := Option ℕ))
    have hm1 := hm0.comp (Primrec.fst (β := Option ℕ))
    have hprev1 : Primrec (fun q : ((List ℕ × ℕ) × ℕ × Option (Option ℕ)) × Option ℕ => q.2) :=
      Primrec.snd
    refine Primrec.option_map (primrec_stepOkL.comp hL1 hm1) ?_
    show Primrec (fun q : (((List ℕ × ℕ) × ℕ × Option (Option ℕ)) × Option ℕ) × Bool => _)
    have hm2 := hm1.comp (Primrec.fst (β := Bool))
    have hprev2 := hprev1.comp (Primrec.fst (β := Bool))
    exact (Primrec.option_casesOn hprev2
      (Primrec.cond Primrec.snd (Primrec.const none) (Primrec.option_some.comp hm2))
      (Primrec.option_some.comp Primrec.snd).to₂).of_eq fun q => by
        rcases q with ⟨⟨⟨⟨L, n⟩, m, ih⟩, prev⟩, ok⟩
        cases prev <;> cases ok <;> rfl
  refine (Primrec.nat_rec' (α := List ℕ × ℕ)
    Primrec.snd (Primrec.const (some none)) hstep.to₂).of_eq fun p => ?_
  rcases p with ⟨L, n⟩
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [firstFailL]
    rw [← ih]

lemma computable₂_assocH : Computable₂ assocH := by
  refine Primrec₂.to_comp ?_
  show Primrec (fun p : ℕ × List ℕ => assocH p.1 p.2)
  unfold assocH
  refine Primrec.option_bind
    (primrec_firstFailL.comp Primrec.snd (Primrec.succ.comp Primrec.fst)) ?_
  show Primrec (fun q : (ℕ × List ℕ) × Option ℕ => _)
  have hk0 : Primrec (fun q : (ℕ × List ℕ) × Option ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
  have hL0 : Primrec (fun q : (ℕ × List ℕ) × Option ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
  have hsome : Primrec (fun q : ((ℕ × List ℕ) × Option ℕ) × ℕ =>
      if q.1.1.1 = 0 then
        if max (Nat.pair 0 0) (max (Nat.pair 1 0) (Nat.pair 2 0)) < q.1.1.2.length then
          some (max (max (getAtD q.1.1.2 0 0) (getAtD q.1.1.2 1 0)) (getAtD q.1.1.2 2 0) + 1)
        else none
      else
        (getAt q.1.1.2 (q.1.1.1 - q.2 - (if q.2 = 0 then 1 else 0)) q.1.1.1).map (· + 1)) := by
    have hk1 := hk0.comp (Primrec.fst (β := ℕ))
    have hL1 := hL0.comp (Primrec.fst (β := ℕ))
    have hk0_1 : Primrec (fun q : ((ℕ × List ℕ) × Option ℕ) × ℕ => q.2) := Primrec.snd
    refine Primrec.ite (Primrec.eq.comp hk1 (Primrec.const 0)) ?_ ?_
    · refine Primrec.ite
        (Primrec.nat_lt.comp
          (Primrec.const (max (Nat.pair 0 0) (max (Nat.pair 1 0) (Nat.pair 2 0))))
          (Primrec.list_length.comp hL1)) ?_ (Primrec.const none)
      have hr0 := primrec_getAtD.comp ((hL1.pair (Primrec.const 0)).pair (Primrec.const 0))
      have hr1 := primrec_getAtD.comp ((hL1.pair (Primrec.const 1)).pair (Primrec.const 0))
      have hr2 := primrec_getAtD.comp ((hL1.pair (Primrec.const 2)).pair (Primrec.const 0))
      exact Primrec.option_some.comp
        (Primrec.succ.comp (Primrec.nat_max.comp (Primrec.nat_max.comp hr0 hr1) hr2))
    · refine Primrec.option_map
        (primrec_getAt.comp ((hL1.pair
          (Primrec.nat_sub.comp (Primrec.nat_sub.comp hk1 hk0_1)
            (Primrec.ite (Primrec.eq.comp hk0_1 (Primrec.const 0))
              (Primrec.const 1) (Primrec.const 0)))).pair hk1))
        (Primrec.succ.comp Primrec.snd).to₂
  exact (Primrec.option_casesOn Primrec.snd (primrec_valOfL.comp hL0 hk0) hsome.to₂).of_eq
    fun q => by rcases q with ⟨⟨k, L⟩, opt⟩; cases opt <;> rfl

lemma valOfL_sound (r : ℕ → Baire) {N m v : ℕ} (h : valOfL (bairePrefix r N) m = some v) :
    v = valOf r m := by
  unfold valOfL at h
  rcases Option.bind_eq_some_iff.mp h with ⟨a, ha, hb⟩
  rcases Option.map_eq_some_iff.mp hb with ⟨b, hb', rfl⟩
  rw [getAt_bairePrefix_eq_some r ha, getAt_bairePrefix_eq_some r hb']
  rfl

lemma valOfL_complete (r : ℕ → Baire) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, valOfL (bairePrefix r N) m = some (valOf r m) := by
  refine ⟨max (Nat.pair (2 * m) 0) (Nat.pair (2 * (m + 1)) 0) + 1, fun N hN => ?_⟩
  unfold valOfL
  rw [getAt_bairePrefix_of_lt r (by omega), getAt_bairePrefix_of_lt r (by omega)]
  rfl

lemma decide_exists_lt_succ (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    (decide (∃ j < m, P j) || decide (P m)) = decide (∃ j < m + 1, P j) := by
  by_cases h1 : ∃ j < m, P j
  · have h2 : ∃ j < m + 1, P j := by
      obtain ⟨j, hj, hp⟩ := h1; exact ⟨j, Nat.lt_succ_of_lt hj, hp⟩
    rw [decide_eq_true h1, decide_eq_true h2]; rfl
  · by_cases hpm : P m
    · have h2 : ∃ j < m + 1, P j := ⟨m, Nat.lt_succ_self m, hpm⟩
      rw [decide_eq_false h1, decide_eq_true hpm, decide_eq_true h2]; rfl
    · have h2 : ¬ ∃ j < m + 1, P j := by
        rintro ⟨j, hj, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact h1 ⟨j, hlt, hp⟩
        · exact hpm hp
      rw [decide_eq_false h1, decide_eq_false hpm, decide_eq_false h2]; rfl

lemma existsDiffL_sound (r : ℕ → Baire) {N i n : ℕ} {b : Bool}
    (h : existsDiffL (bairePrefix r N) i n = some b) :
    b = decide (∃ m < n, r i m ≠ valOf r m) := by
  induction n generalizing b with
  | zero =>
    simp [existsDiffL] at h
    subst h; simp
  | succ m ih =>
    simp only [existsDiffL] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨prev, hprev, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨rim, hrim, h2⟩
    rcases Option.map_eq_some_iff.mp h2 with ⟨vm, hvm, rfl⟩
    rw [ih hprev, getAt_bairePrefix_eq_some r hrim, valOfL_sound r hvm]
    exact decide_exists_lt_succ (fun j => r i j ≠ valOf r j) m

lemma existsDiffL_complete (r : ℕ → Baire) (i n : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, existsDiffL (bairePrefix r N) i n =
      some (decide (∃ m < n, r i m ≠ valOf r m)) := by
  induction n with
  | zero => exact ⟨0, fun _ _ => by simp [existsDiffL]⟩
  | succ m ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    obtain ⟨N₂, hN₂⟩ := valOfL_complete r m
    refine ⟨max (max N₁ N₂) (Nat.pair i m + 1), fun N hN => ?_⟩
    simp only [existsDiffL]
    rw [hN₁ N (by omega), Option.bind_some,
      getAt_bairePrefix_of_lt r (by omega), Option.bind_some,
      hN₂ N (by omega), Option.map_some]
    congr 1
    exact decide_exists_lt_succ (fun j => r i j ≠ valOf r j) m

lemma stepOkL_sound (r : ℕ → Baire) {N i : ℕ} {b : Bool}
    (h : stepOkL (bairePrefix r N) i = some b) : b = stepOk r i := by
  unfold stepOkL at h
  dsimp only at h
  rw [length_bairePrefix] at h
  split_ifs at h with hlt
  rcases Option.map_eq_some_iff.mp h with ⟨ex, hex, rfl⟩
  rw [getAtD_bairePrefix_of_lt r (by omega), getAtD_bairePrefix_of_lt r (by omega)] at hex
  rw [existsDiffL_sound r hex, getAtD_bairePrefix_of_lt r (by omega),
    getAtD_bairePrefix_of_lt r (by omega), getAtD_bairePrefix_of_lt r (by omega),
    getAtD_bairePrefix_of_lt r (by omega), getAtD_bairePrefix_of_lt r (by omega)]
  rfl

lemma stepOkL_complete (r : ℕ → Baire) (i : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, stepOkL (bairePrefix r N) i = some (stepOk r i) := by
  obtain ⟨N₁, hN₁⟩ := existsDiffL_complete r i (witOf r i + 1)
  let B := max (max (Nat.pair 0 0) (Nat.pair 1 0))
    (max (Nat.pair 2 0) (max (Nat.pair (2 * i) 0) (Nat.pair (2 * (i + 1)) 0))) + 1
  refine ⟨max N₁ B, fun N hN => ?_⟩
  unfold stepOkL
  dsimp only
  rw [length_bairePrefix, if_pos (by dsimp only [B] at hN; omega),
    getAtD_bairePrefix_of_lt r (by dsimp only [B] at hN; omega),
    getAtD_bairePrefix_of_lt r (by dsimp only [B] at hN; omega),
    getAtD_bairePrefix_of_lt r (by dsimp only [B] at hN; omega),
    getAtD_bairePrefix_of_lt r (by dsimp only [B] at hN; omega),
    getAtD_bairePrefix_of_lt r (by dsimp only [B] at hN; omega)]
  change (existsDiffL (bairePrefix r N) i (witOf r i + 1)).map _ = _
  rw [hN₁ N (by omega), Option.map_some]
  rfl

lemma firstFailL_sound (r : ℕ → Baire) {N n : ℕ} {o : Option ℕ}
    (h : firstFailL (bairePrefix r N) n = some o) : o = firstFail r n := by
  induction n generalizing o with
  | zero => simp [firstFailL, firstFail] at h ⊢; exact h.symm
  | succ m ih =>
    simp only [firstFailL] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨prev, hprev, h1⟩
    rcases Option.map_eq_some_iff.mp h1 with ⟨ok, hok, rfl⟩
    rw [ih hprev, stepOkL_sound r hok]
    rfl

lemma firstFailL_complete (r : ℕ → Baire) (n : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, firstFailL (bairePrefix r N) n = some (firstFail r n) := by
  induction n with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    obtain ⟨N₂, hN₂⟩ := stepOkL_complete r m
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    simp only [firstFailL, firstFail]
    rw [hN₁ N (by omega), Option.bind_some, hN₂ N (by omega), Option.map_some]

lemma assocH_sound (r : ℕ → Baire) {k N v : ℕ}
    (h : assocH k (bairePrefix r N) = some v) : v = hFun r k := by
  unfold assocH at h
  rcases Option.bind_eq_some_iff.mp h with ⟨optFail, hff, h1⟩
  have hff' := firstFailL_sound r hff
  subst hff'
  unfold hFun
  cases hcase : firstFail r (k + 1) with
  | none =>
    rw [hcase] at h1
    exact valOfL_sound r h1
  | some k0 =>
    rw [hcase] at h1
    dsimp only at h1 ⊢
    by_cases hk : k = 0
    · rw [if_pos hk, length_bairePrefix] at h1
      rw [if_pos hk]
      split_ifs at h1 with hlt
      have hv := Option.some.inj h1
      rw [← hv, getAtD_bairePrefix_of_lt r (by omega),
        getAtD_bairePrefix_of_lt r (by omega), getAtD_bairePrefix_of_lt r (by omega)]
    · rw [if_neg hk] at h1 ⊢
      rcases Option.map_eq_some_iff.mp h1 with ⟨x, hx, rfl⟩
      rw [getAt_bairePrefix_eq_some r hx]

lemma assocH_complete (r : ℕ → Baire) (k : ℕ) :
    ∃ N : ℕ, assocH k (bairePrefix r N) = some (hFun r k) := by
  obtain ⟨N₁, hN₁⟩ := firstFailL_complete r (k + 1)
  obtain ⟨N₂, hN₂⟩ := valOfL_complete r k
  cases hcase : firstFail r (k + 1) with
  | none =>
    refine ⟨max N₁ N₂, ?_⟩
    unfold assocH hFun
    rw [hN₁ _ (le_max_left _ _), Option.bind_some, hcase, hN₂ _ (le_max_right _ _)]
  | some k0 =>
    by_cases hk : k = 0
    · let B := max (Nat.pair 0 0) (max (Nat.pair 1 0) (Nat.pair 2 0)) + 1
      refine ⟨max N₁ B, ?_⟩
      unfold assocH hFun
      rw [hN₁ _ (le_max_left _ _), Option.bind_some, hcase]
      dsimp only
      rw [if_pos hk, if_pos hk, length_bairePrefix, if_pos (by dsimp only [B]; omega),
        getAtD_bairePrefix_of_lt r (by dsimp only [B]; omega),
        getAtD_bairePrefix_of_lt r (by dsimp only [B]; omega),
        getAtD_bairePrefix_of_lt r (by dsimp only [B]; omega)]
    · let idx := k - k0 - (if k0 = 0 then 1 else 0)
      refine ⟨max N₁ (Nat.pair idx k + 1), ?_⟩
      unfold assocH hFun
      rw [hN₁ _ (le_max_left _ _), Option.bind_some, hcase]
      dsimp only
      rw [if_neg hk, if_neg hk,
        getAt_bairePrefix_of_lt r (by dsimp only [idx]; omega), Option.map_some]

lemma isComputableDiag_hFun : IsComputableDiag hFun :=
  ⟨⟨assocH, computable₂_assocH, assocH_complete, fun r _ _ _ h => assocH_sound r h⟩, hFun_isDiag⟩

/-- Finite prefix builder for effective transfinite recursion using `Code.evaln`. -/
noncomputable def buildPrefix (self : Code) (e fuel : ℕ) : ℕ → Option (List ℕ)
  | 0 => some []
  | m + 1 =>
    (buildPrefix self e fuel m).bind fun L =>
    (Code.evaln fuel gStdCode (Nat.pair e (Nat.unpair m).1)).bind fun x =>
    (Code.evaln fuel self (Nat.pair x (Nat.unpair m).2)).map fun v =>
      L ++ [v]

lemma primrec_evalEntry :
    Primrec (fun p : (Code × ℕ) × (ℕ × ℕ) =>
      (Code.evaln p.2.1 gStdCode (Nat.pair p.1.2 (Nat.unpair p.2.2).1)).bind fun x =>
        Code.evaln p.2.1 p.1.1 (Nat.pair x (Nat.unpair p.2.2).2)) := by
  have hself : Primrec (fun p : (Code × ℕ) × (ℕ × ℕ) => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have he : Primrec (fun p : (Code × ℕ) × (ℕ × ℕ) => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hfuel : Primrec (fun p : (Code × ℕ) × (ℕ × ℕ) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hm : Primrec (fun p : (Code × ℕ) × (ℕ × ℕ) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  refine Primrec.option_bind
    (Code.primrec_evaln.comp ((hfuel.pair (Primrec.const gStdCode)).pair
      (Primrec₂.natPair.comp he (Primrec.fst.comp (Primrec.unpair.comp hm))))) ?_
  show Primrec (fun q : ((Code × ℕ) × (ℕ × ℕ)) × ℕ => _)
  exact Code.primrec_evaln.comp
    (((hfuel.comp (Primrec.fst (β := ℕ))).pair (hself.comp (Primrec.fst (β := ℕ)))).pair
      (Primrec₂.natPair.comp Primrec.snd
        (Primrec.snd.comp (Primrec.unpair.comp (hm.comp (Primrec.fst (β := ℕ)))))))

lemma primrec_optAppend :
    Primrec₂ (fun (oL : Option (List ℕ)) (ov : Option ℕ) =>
      oL.bind fun L => ov.map fun v => L ++ [v]) := by
  show Primrec (fun p : Option (List ℕ) × Option ℕ => _)
  refine Primrec.option_bind Primrec.fst ?_
  show Primrec (fun q : (Option (List ℕ) × Option ℕ) × List ℕ => _)
  refine Primrec.option_map (Primrec.snd.comp Primrec.fst) ?_
  show Primrec (fun q : ((Option (List ℕ) × Option ℕ) × List ℕ) × ℕ => _)
  exact Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd

lemma primrec_buildPrefix :
    Primrec (fun q : ((Code × ℕ) × ℕ) × ℕ => buildPrefix q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  have hstep : Primrec (fun q : (((Code × ℕ) × ℕ) × ℕ) × ℕ × Option (List ℕ) =>
      q.2.2.bind fun L =>
      ((Code.evaln q.1.1.2 gStdCode (Nat.pair q.1.1.1.2 (Nat.unpair q.2.1).1)).bind fun x =>
        Code.evaln q.1.1.2 q.1.1.1.1 (Nat.pair x (Nat.unpair q.2.1).2)).map fun v =>
        L ++ [v]) := by
    have hce : Primrec (fun q : (((Code × ℕ) × ℕ) × ℕ) × ℕ × Option (List ℕ) => q.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hfuel : Primrec (fun q : (((Code × ℕ) × ℕ) × ℕ) × ℕ × Option (List ℕ) => q.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hm : Primrec (fun q : (((Code × ℕ) × ℕ) × ℕ) × ℕ × Option (List ℕ) => q.2.1) :=
      Primrec.fst.comp Primrec.snd
    exact primrec_optAppend.comp (Primrec.snd.comp Primrec.snd)
      (primrec_evalEntry.comp (hce.pair (hfuel.pair hm)))
  refine (Primrec.nat_rec' (α := ((Code × ℕ) × ℕ) × ℕ)
    Primrec.snd (Primrec.const (some [])) hstep.to₂).of_eq fun q => ?_
  rcases q with ⟨⟨⟨self, e⟩, fuel⟩, n⟩
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [buildPrefix] at ih ⊢
    rw [ih]
    cases buildPrefix self e fuel m with
    | none => rfl
    | some L =>
      simp only [Option.bind_some]
      cases Code.evaln fuel gStdCode (Nat.pair e (Nat.unpair m).1) <;> rfl

noncomputable def tryStep (self : Code) (p s : ℕ) : Option ℕ :=
  (buildPrefix self p.unpair.1 s.unpair.2 s.unpair.1).bind (assocH p.unpair.2)

lemma computable₂_tryStep : Computable₂ (fun q : Code × ℕ => tryStep q.1 q.2) := by
  refine Computable₂.mk ?_
  unfold tryStep
  refine Computable.option_bind ?_ ?_
  · exact (primrec_buildPrefix.comp
      ((((Primrec.fst.comp Primrec.fst).pair
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))).pair
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).pair
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).to_comp
  · exact (computable₂_assocH.comp
      (Primrec.snd.comp
        (Primrec.unpair.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).to_comp
      Computable.snd).to₂

noncomputable def hStarStep (self : Code) (p : ℕ) : Part ℕ :=
  if p.unpair.1 = 1 then Part.some 0 else Nat.rfindOpt (tryStep self p)

lemma partrec₂_hStarStep : Partrec₂ hStarStep := by
  refine Partrec.to₂ (partrec_ite_prim
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.const 1))
    (Computable.const 0).partrec
    (Partrec.rfindOpt computable₂_tryStep))

noncomputable def hStarCode : Code :=
  (Code.fixed_point₂ partrec₂_hStarStep).choose

lemma hStarCode_spec : hStarCode.eval = hStarStep hStarCode :=
  (Code.fixed_point₂ partrec₂_hStarStep).choose_spec

noncomputable def hStarFn (e k : ℕ) : ℕ :=
  letI := Classical.dec (hStarCode.eval (Nat.pair e k)).Dom
  if hd : (hStarCode.eval (Nat.pair e k)).Dom then (hStarCode.eval (Nat.pair e k)).get hd else 0

lemma buildPrefix_eq_bairePrefix {e fuel N : ℕ} {ge : ℕ → ℕ} {H : ℕ → Baire}
    (hge : ∀ n, gStd e n = Part.some (ge n))
    (hH : ∀ n m, hStarCode.eval (Nat.pair (ge n) m) = Part.some (H (ge n) m))
    {L : List ℕ} (hL : buildPrefix hStarCode e fuel N = some L) :
    L = bairePrefix (fun n => H (ge n)) N := by
  induction N generalizing L with
  | zero =>
    simp [buildPrefix, bairePrefix] at hL ⊢
    exact hL
  | succ m ih =>
    simp only [buildPrefix] at hL
    rcases Option.bind_eq_some_iff.mp hL with ⟨L₀, hL₀, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨x, hx, h2⟩
    rcases Option.map_eq_some_iff.mp h2 with ⟨v, hv, rfl⟩
    have hx_eval : x ∈ gStd e (Nat.unpair m).1 := Code.evaln_sound hx
    rw [hge (Nat.unpair m).1] at hx_eval
    have hx_eq : x = ge (Nat.unpair m).1 := Part.mem_some_iff.mp hx_eval
    subst hx_eq
    have hv_eval : v ∈ hStarCode.eval (Nat.pair (ge (Nat.unpair m).1) (Nat.unpair m).2) :=
      Code.evaln_sound hv
    rw [hH (Nat.unpair m).1 (Nat.unpair m).2] at hv_eval
    have hv_eq : v = H (ge (Nat.unpair m).1) (Nat.unpair m).2 :=
      Part.mem_some_iff.mp hv_eval
    subst hv_eq
    rw [ih hL₀]
    simp [bairePrefix, List.range_succ]

lemma exists_fuel_buildPrefix {e N : ℕ} {ge : ℕ → ℕ} {H : ℕ → Baire}
    (hge : ∀ n, gStd e n = Part.some (ge n))
    (hH : ∀ n m, hStarCode.eval (Nat.pair (ge n) m) = Part.some (H (ge n) m)) :
    ∃ fuel : ℕ, buildPrefix hStarCode e fuel N = some (bairePrefix (fun n => H (ge n)) N) := by
  have hmono : ∀ {f₁ f₂ M L}, f₁ ≤ f₂ →
      buildPrefix hStarCode e f₁ M = some L → buildPrefix hStarCode e f₂ M = some L := by
    intro f₁ f₂ M L hle hM
    induction M generalizing L with
    | zero => exact hM
    | succ m ih =>
      simp only [buildPrefix] at hM ⊢
      rcases Option.bind_eq_some_iff.mp hM with ⟨L₀, hL₀, h1⟩
      rcases Option.bind_eq_some_iff.mp h1 with ⟨x, hx, h2⟩
      rcases Option.map_eq_some_iff.mp h2 with ⟨v, hv, rfl⟩
      rw [ih hL₀, Option.bind_some, Code.evaln_mono hle hx, Option.bind_some,
        Code.evaln_mono hle hv, Option.map_some]
  induction N with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    obtain ⟨f₀, hf₀⟩ := ih
    have hx_mem : ge (Nat.unpair m).1 ∈ gStdCode.eval (Nat.pair e (Nat.unpair m).1) := by
      change ge (Nat.unpair m).1 ∈ gStd e (Nat.unpair m).1
      rw [hge]; exact Part.mem_some _
    obtain ⟨f₁, hf₁⟩ := Code.evaln_complete.mp hx_mem
    have hv_mem : H (ge (Nat.unpair m).1) (Nat.unpair m).2 ∈
        hStarCode.eval (Nat.pair (ge (Nat.unpair m).1) (Nat.unpair m).2) := by
      rw [hH]; exact Part.mem_some _
    obtain ⟨f₂, hf₂⟩ := Code.evaln_complete.mp hv_mem
    let F := max f₀ (max f₁ f₂)
    refine ⟨F, ?_⟩
    simp only [buildPrefix]
    rw [hmono (le_max_left _ _) hf₀, Option.bind_some,
      Code.evaln_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hf₁, Option.bind_some,
      Code.evaln_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hf₂, Option.map_some]
    simp [bairePrefix, List.range_succ]

lemma hStarCode_total_and_spec :
    (∀ e : ℕ, KleeneO e → ∀ k : ℕ, hStarCode.eval (Nat.pair e k) = Part.some (hStarFn e k)) ∧
    IsHStar gStd hFun hStarFn := by
  have hmain : ∀ e : ℕ, KleeneO e →
      (∀ k : ℕ, (hStarCode.eval (Nat.pair e k)).Dom) ∧
      (e = 1 → ∀ k : ℕ, hStarCode.eval (Nat.pair e k) = Part.some 0) ∧
      (e ≠ 1 → ∃ ge : ℕ → ℕ, (∀ n, gStd e n = Part.some (ge n)) ∧
        ∀ k : ℕ, hStarCode.eval (Nat.pair e k) = Part.some (hFun (fun n => hStarFn (ge n)) k)) := by
    intro e he
    induction e using wf_kleeneLt.induction with
    | h e ih =>
      by_cases h1 : e = 1
      · subst h1
        have h0 : ∀ k, hStarCode.eval (Nat.pair 1 k) = Part.some 0 := fun k => by
          rw [hStarCode_spec]; simp [hStarStep]
        exact ⟨fun k => by rw [h0 k]; exact trivial, fun _ => h0, fun hne => absurd rfl hne⟩
      · obtain ⟨hdom, hspec⟩ := isUniformPredEnum_gStd.2 e he h1
        let ge (n : ℕ) : ℕ := (gStd e n).get (hdom n)
        have hge : ∀ n, gStd e n = Part.some (ge n) := fun n =>
          (Part.eq_some_iff.mpr (Part.get_mem (hdom n)))
        have hlt_ge : ∀ n, KleeneLt (ge n) e := fun n => (hspec (ge n)).mpr ⟨n, hge n⟩
        have hih_ge : ∀ n m, hStarCode.eval (Nat.pair (ge n) m) = Part.some (hStarFn (ge n) m) := by
          intro n m
          have hdom_nm := (ih (ge n) (hlt_ge n) (kleeneO_of_lt_left (hlt_ge n))).1 m
          unfold hStarFn
          simp only [dif_pos hdom_nm]
          exact Part.eq_some_iff.mpr (Part.get_mem hdom_nm)
        have heval_k : ∀ k, hStarCode.eval (Nat.pair e k) =
            Part.some (hFun (fun n => hStarFn (ge n)) k) := by
          intro k
          rw [hStarCode_spec]
          simp only [hStarStep, Nat.unpair_pair, if_neg h1]
          obtain ⟨N, hN⟩ := assocH_complete (fun n => hStarFn (ge n)) k
          obtain ⟨fuel, hfuel⟩ := exists_fuel_buildPrefix (N := N) hge hih_ge
          have htry : tryStep hStarCode (Nat.pair e k) (Nat.pair N fuel) =
              some (hFun (fun n => hStarFn (ge n)) k) := by
            simp [tryStep, hfuel, hN]
          have hdom_rf : (Nat.rfindOpt (tryStep hStarCode (Nat.pair e k))).Dom :=
            Nat.rfindOpt_dom.mpr ⟨Nat.pair N fuel, by simp [htry]⟩
          have hmem := Part.get_mem hdom_rf
          have hspec_rf := Nat.rfindOpt_spec hmem
          obtain ⟨s, hs⟩ := hspec_rf
          have htry_s : tryStep hStarCode (Nat.pair e k) s =
              (buildPrefix hStarCode e s.unpair.2 s.unpair.1).bind (assocH k) := by
            simp [tryStep]
          rw [htry_s] at hs
          rcases Option.bind_eq_some_iff.mp hs with ⟨L, hL, hassoc⟩
          have hLeq := buildPrefix_eq_bairePrefix hge hih_ge hL
          rw [hLeq] at hassoc
          have hv := assocH_sound (fun n => hStarFn (ge n)) hassoc
          rw [← hv]
          exact Part.eq_some_iff.mpr hmem
        refine ⟨fun k => by rw [heval_k k]; exact trivial, fun he1 => absurd he1 h1,
          fun _ => ⟨ge, hge, heval_k⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e he k
    have hdom := (hmain e he).1 k
    unfold hStarFn
    simp only [dif_pos hdom]
    exact Part.eq_some_iff.mpr (Part.get_mem hdom)
  · funext k
    have h0 := (hmain 1 (Or.inl rfl)).2.1 rfl k
    unfold hStarFn
    have hdom : (hStarCode.eval (Nat.pair 1 k)).Dom := by rw [h0]; exact trivial
    simp only [dif_pos hdom]
    exact Part.some_injective ((Part.eq_some_iff.mpr (Part.get_mem hdom)).symm.trans h0)
  · intro e he hne1
    obtain ⟨ge, hge, heval⟩ := (hmain e he).2.2 hne1
    refine ⟨ge, hge, funext fun k => ?_⟩
    have hdom : (hStarCode.eval (Nat.pair e k)).Dom := by rw [heval k]; exact trivial
    unfold hStarFn
    simp only [dif_pos hdom]
    exact Part.some_injective ((Part.eq_some_iff.mpr (Part.get_mem hdom)).symm.trans (heval k))

lemma isUniformlyComputableOnO_hStarFn : IsUniformlyComputableOnO hStarFn :=
  ⟨fun e k => hStarCode.eval (Nat.pair e k),
   (Code.eval_part.comp (Computable.const hStarCode) Primrec₂.natPair.to_comp).to₂,
   hStarCode_total_and_spec.1⟩

lemma hStarFn_eq_hFun {e : ℕ} (he : KleeneO e) (hne1 : e ≠ 1) {ge : ℕ → ℕ}
    (hge : ∀ n, gStd e n = Part.some (ge n)) :
    hStarFn e = hFun (fun n => hStarFn (ge n)) := by
  obtain ⟨ge', hge', hHe⟩ := hStarCode_total_and_spec.2.2 e he hne1
  have hEq : ge = ge' := funext fun n => Part.some_injective ((hge n).symm.trans (hge' n))
  rw [hEq, hHe]

/-! ### Part 5: Successor chains, limit encoder, and maximal path `P` -/

def succIter (a : ℕ) : ℕ → ℕ
  | 0 => a
  | t + 1 => 2 ^ (succIter a t)

lemma primrec_succIter (a : ℕ) : Primrec (succIter a) := by
  have hstep : Primrec (fun q : ℕ × ℕ × ℕ => 2 ^ q.2.2) :=
    primrec_nat_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec' (α := ℕ) Primrec.id (Primrec.const a) hstep.to₂).of_eq fun t => ?_
  induction t with
  | zero => rfl
  | succ m ih =>
    dsimp only [id, succIter] at ih ⊢
    exact congrArg (2 ^ ·) ih

lemma succIter_mem_O {a : ℕ} (ha : KleeneO a) (t : ℕ) : KleeneO (succIter a t) := by
  induction t with
  | zero => exact ha
  | succ k ih => exact kleeneO_succ ih

lemma succIter_gt_one {a : ℕ} (ha : KleeneO a) {t : ℕ} (ht : 0 < t) : 1 < succIter a t := by
  cases t with
  | zero => omega
  | succ k =>
    have hpos : 0 < succIter a k := kleeneO_pos (succIter_mem_O ha k)
    have h2 : 2 ≤ 2 ^ (succIter a k) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (succIter a k) := Nat.pow_le_pow_right (by norm_num) hpos
    exact lt_of_lt_of_le (by norm_num) h2

lemma succIter_lt_succ {a : ℕ} (ha : KleeneO a) (t : ℕ) :
    KleeneLt (succIter a t) (succIter a (t + 1)) :=
  kleeneLt_succ (succIter_mem_O ha t)

lemma succIter_lt_of_lt {a : ℕ} (ha : KleeneO a) {t₁ t₂ : ℕ} (h : t₁ < t₂) :
    KleeneLt (succIter a t₁) (succIter a t₂) :=
  kleeneLt_mono_seq (succIter_lt_succ ha) h

lemma lt_succIter_imp {a x : ℕ} (ha : KleeneO a) (t : ℕ) (h : KleeneLt x (succIter a t)) :
    x = a ∨ KleeneLt x a ∨ ∃ s < t, x = succIter a s := by
  induction t with
  | zero => exact Or.inr (Or.inl h)
  | succ k ih =>
    rcases (kleeneLt_two_pow_iff (succIter_mem_O ha k)).mp h with rfl | hlt
    · exact Or.inr (Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩)
    · rcases ih hlt with rfl | hxa | ⟨s, hsk, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hxa)
      · exact Or.inr (Or.inr ⟨s, Nat.lt_succ_of_lt hsk, rfl⟩)

def IsGood (a : ℕ) : Prop :=
  KleeneO a ∧
  hStarFn a 0 < hStarFn (succIter a 1) 0 ∧
  ∀ t : ℕ, 1 ≤ t → hStarFn (succIter a (t + 1)) 0 = hStarFn (succIter a t) 0 + 1

lemma hFun_zero_of_stepOk_false {r : ℕ → Baire} (h : stepOk r 0 = false) :
    hFun r 0 = max (max (r 0 0) (r 1 0)) (r 2 0) + 1 := by
  unfold hFun
  have hff : firstFail r 1 = some 0 := by simp [firstFail, h]
  rw [hff]; simp

lemma isGood_of_two' {a : ℕ} (ha : KleeneO a)
    (h1 : hStarFn a 0 < hStarFn (succIter a 1) 0)
    (h2 : hStarFn (succIter a 2) 0 = hStarFn (succIter a 1) 0 + 1) :
    IsGood a := by
  have hall : ∀ t : ℕ, 1 ≤ t →
      hStarFn (succIter a (t + 1)) 0 = hStarFn (succIter a t) 0 + 1 ∧
      hStarFn (succIter a (t - 1)) 0 < hStarFn (succIter a t) 0 := by
    intro t ht
    induction t with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => exact ⟨h2, h1⟩
      | succ k =>
        obtain ⟨hmk, hprev⟩ := ih (by omega)
        simp only [Nat.add_sub_cancel] at hprev
        change hStarFn (succIter a (k + 2)) 0 = hStarFn (succIter a (k + 1)) 0 + 1 at hmk
        have hgt_s : 1 < succIter a (k + 2) := succIter_gt_one ha (by omega)
        have hgt_s1 : 1 < succIter a (k + 1) := succIter_gt_one ha (by omega)
        obtain ⟨ge, hge, hHe⟩ := hStarCode_total_and_spec.2.2
          (succIter a (k + 3)) (succIter_mem_O ha (k + 3))
          (ne_of_gt (succIter_gt_one ha (by omega)))
        have hge0 : ge 0 = succIter a (k + 2) := by
          have := (hge 0).symm.trans (gStd_succ_zero hgt_s)
          exact Part.some_injective this
        have hge1 : ge 1 = succIter a (k + 1) := by
          have := (hge 1).symm.trans ((gStd_succ_succ hgt_s 0).trans (gStd_succ_zero hgt_s1))
          exact Part.some_injective this
        have hge2 : ge 2 = succIter a k := by
          cases k with
          | zero =>
            by_cases ha1 : a = 1
            · subst ha1
              have := (hge 2).symm.trans ((gStd_succ_succ hgt_s 1).trans
                ((gStd_succ_succ hgt_s1 0).trans (gStd_two 0)))
              exact Part.some_injective this
            · have ha_gt : 1 < a := by have := kleeneO_pos ha; omega
              have := (hge 2).symm.trans ((gStd_succ_succ hgt_s 1).trans
                ((gStd_succ_succ hgt_s1 0).trans (gStd_succ_zero ha_gt)))
              exact Part.some_injective this
          | succ j =>
            have hgt_s2 : 1 < succIter a (j + 1) := succIter_gt_one ha (by omega)
            have := (hge 2).symm.trans ((gStd_succ_succ hgt_s 1).trans
              ((gStd_succ_succ hgt_s1 0).trans (gStd_succ_zero hgt_s2)))
            exact Part.some_injective this
        have hr0 : hStarFn (ge 0) 0 = hStarFn (succIter a (k + 2)) 0 := by rw [hge0]
        have hr1 : hStarFn (ge 1) 0 = hStarFn (succIter a (k + 1)) 0 := by rw [hge1]
        have hr2 : hStarFn (ge 2) 0 = hStarFn (succIter a k) 0 := by rw [hge2]
        have hnotlt : ¬ (hStarFn (ge 0) 0 < hStarFn (ge 1) 0) := by omega
        have hsf : stepOk (fun n => hStarFn (ge n)) 0 = false := by
          simp [stepOk, hnotlt]
        have hval0 : hStarFn (succIter a (k + 3)) 0 = hStarFn (succIter a (k + 2)) 0 + 1 := by
          rw [congrFun hHe 0, hFun_zero_of_stepOk_false hsf, hr0, hr1, hr2]
          rw [max_eq_left (by omega), max_eq_left (by omega)]
        exact ⟨hval0, by simp only [Nat.add_sub_cancel]; omega⟩
  exact ⟨ha, h1, fun t ht => (hall t ht).1⟩

lemma isGood_one : IsGood 1 := by
  have h1 : hStarFn 1 0 = 0 := congrFun hStarCode_total_and_spec.2.1 0
  have h2 : hStarFn 2 0 = 1 := by
    have hHe := hStarFn_eq_hFun (show KleeneO 2 from succIter_mem_O (Or.inl rfl) 1)
      (by norm_num) (ge := fun _ => 1) gStd_two
    have hsf : stepOk (fun _ => hStarFn 1) 0 = false := by simp [stepOk, h1]
    rw [congrFun hHe 0, hFun_zero_of_stepOk_false hsf, h1]
    norm_num
  have h4 : hStarFn 4 0 = 2 := by
    have hgt2 : (1 : ℕ) < 2 := by norm_num
    obtain ⟨ge, hge, hHe⟩ := hStarCode_total_and_spec.2.2 4
      (succIter_mem_O (Or.inl rfl) 2) (by norm_num)
    have hge0 : ge 0 = 2 := Part.some_injective ((hge 0).symm.trans (gStd_succ_zero (a := 2) hgt2))
    have hge1 : ge 1 = 1 := Part.some_injective
      ((hge 1).symm.trans ((gStd_succ_succ (a := 2) hgt2 0).trans (gStd_two 0)))
    have hge2 : ge 2 = 1 := Part.some_injective
      ((hge 2).symm.trans ((gStd_succ_succ (a := 2) hgt2 1).trans (gStd_two 1)))
    have hsf : stepOk (fun n => hStarFn (ge n)) 0 = false := by
      simp [stepOk, hge0, hge1, h1, h2]
    rw [congrFun hHe 0, hFun_zero_of_stepOk_false hsf, hge0, hge1, hge2, h1, h2]
    norm_num
  exact isGood_of_two' (Or.inl rfl) (by simp [succIter, h1, h2]) (by simp [succIter, h2, h4])

lemma isGood_succIter_add {a : ℕ} (hg : IsGood a) (t d : ℕ) (ht : 1 ≤ t) :
    hStarFn (succIter a (t + d)) 0 = hStarFn (succIter a t) 0 + d := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [show t + (k + 1) = (t + k) + 1 by omega, hg.2.2 (t + k) (by omega), ih]
    omega

/-- Limit encoder: given `IsGood a` and a computable `f` avoiding all nodes `≤_𝒪 a` and
`succIter a t`, builds a good limit notation `e = 3 * 5^c` above all `succIter a t` with
`hStarFn e = f`. -/
lemma exists_limit_encoder {a : ℕ} (hg : IsGood a) {f : Baire} (hf : Computable f)
    (havoid : ∀ x : ℕ, (x = a ∨ KleeneLt x a ∨ ∃ t : ℕ, x = succIter a t) → hStarFn x ≠ f) :
    ∃ e : ℕ, KleeneO e ∧ IsGood e ∧ (∀ t : ℕ, KleeneLt (succIter a t) e) ∧ hStarFn e = f := by
  -- Define a computable effective recursion building the list `[t_0, t_1, ..., t_k]`
  let predNode (L : List ℕ) (k : ℕ) : Part ℕ :=
    if k % 2 = 0 then
      Part.some (succIter a (L.getD (k / 2) 0))
    else
      let j := k / 2
      gStd (succIter a (L.getD (j.unpair.1 + 1) 0)) j.unpair.2
  have hpred_part : Partrec₂ predNode := by
    show Partrec (fun q : List ℕ × ℕ => predNode q.1 q.2)
    unfold predNode
    refine partrec_ite_prim
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
        (Primrec.const 0)) ?_ ?_
    · have hget : Computable (fun q : List ℕ × ℕ => q.1.getD (q.2 / 2) 0) :=
        Computable.option_getD
          (Computable.list_getElem?.comp Computable.fst
            (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))
          (Computable.const 0)
      exact ((primrec_succIter a).to_comp.comp hget).partrec
    · have hj : Computable (fun q : List ℕ × ℕ => q.2 / 2) :=
        Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)
      have hget : Computable (fun q : List ℕ × ℕ => q.1.getD ((q.2 / 2).unpair.1 + 1) 0) :=
        Computable.option_getD
          (Computable.list_getElem?.comp Computable.fst
            (Computable.succ.comp (Computable.fst.comp (Computable.unpair.comp hj))))
          (Computable.const 0)
      exact partrec₂_gStd.comp ((primrec_succIter a).to_comp.comp hget)
        (Computable.snd.comp (Computable.unpair.comp hj))
  let findWit (x : ℕ) : Part ℕ :=
    Nat.rfind fun m => (hStarCode.eval (Nat.pair x m)).map fun v => decide (v ≠ f m)
  have hfindWit_part : Partrec findWit := by
    refine Partrec.rfind ?_
    show Partrec (fun p : ℕ × ℕ =>
      (hStarCode.eval (Nat.pair p.1 p.2)).map fun v => decide (v ≠ f p.2))
    refine Partrec.map
      (Code.eval_part.comp (Computable.const hStarCode) Primrec₂.natPair.to_comp) ?_
    have hneq : Primrec₂ (fun u v : ℕ => decide (u ≠ v)) :=
      (Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd)
        (Primrec.const false) (Primrec.const true)).to₂.of_eq fun u v => by
          by_cases h : u = v <;> simp [h]
    exact (hneq.to_comp.comp Computable.snd
      (hf.comp (Computable.snd.comp Computable.fst))).to₂
  let stepList (L : List ℕ) (k : ℕ) : Part (List ℕ) :=
    (predNode L k).bind fun x =>
    (findWit x).map fun w =>
      L ++ [L.getD k 0 + 3 + Nat.pair (f k) w]
  have hstepList_part : Partrec₂ stepList := by
    show Partrec (fun p : List ℕ × ℕ => stepList p.1 p.2)
    unfold stepList
    refine Partrec.bind hpred_part ?_
    show Partrec (fun p : (List ℕ × ℕ) × ℕ => _)
    refine Partrec.map (hfindWit_part.comp Computable.snd) ?_
    show Computable (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => _)
    refine Computable.list_concat.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst)) ?_
    have hk : Computable (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => q.1.1.2) :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hL : Computable (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => q.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have htk : Computable (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => q.1.1.1.getD q.1.1.2 0) :=
      Computable.option_getD (Computable.list_getElem?.comp hL hk) (Computable.const 0)
    exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp htk (Computable.const 3))
      (Primrec₂.natPair.to_comp.comp (hf.comp hk) Computable.snd)
  let tListPart (n : ℕ) : Part (List ℕ) :=
    n.rec (Part.some [2]) fun k ih => ih.bind fun L => stepList L k
  have htList_part : Partrec tListPart :=
    Partrec.nat_rec Computable.id (Computable.const [2]).partrec
      (hstepList_part.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.snd)).to₂
  let phiPart (n : ℕ) : Part ℕ :=
    (tListPart n).map fun L => succIter a (L.getD n 0)
  have hphi_part : Nat.Partrec phiPart :=
    Partrec.nat_iff.mp (Partrec.map htList_part
      (((primrec_succIter a).to_comp.comp
        (Computable.option_getD
          (Computable.list_getElem?.comp Computable.snd Computable.fst)
          (Computable.const 0))).to₂))
  obtain ⟨cCode, hcCode⟩ := Code.exists_code.mp hphi_part
  let c : ℕ := Code.encodeCode cCode
  have hc_eval : ∀ n, (Code.ofNatCode c).eval n = phiPart n := fun n => by
    have : Code.ofNatCode c = cCode := Denumerable.ofNat_encode cCode
    rw [this, hcCode]
  -- Prove by induction on n that tListPart n halts with a valid list of length n + 1
  have htList_spec : ∀ n : ℕ, ∃ L : List ℕ,
      tListPart n = Part.some L ∧
      L.length = n + 1 ∧
      L.getD 0 0 = 2 ∧
      (∀ i < n, L.getD (i + 1) 0 ≥ L.getD i 0 + 3) ∧
      (∀ i ≤ n, (tListPart i).map (fun M => M.getD i 0) = Part.some (L.getD i 0)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨[2], rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; rfl
    | succ k ih =>
      obtain ⟨L, hL, hlen, h0, hstep, hpref⟩ := ih
      have hL_ge2 : ∀ i ≤ k, 2 ≤ L.getD i 0 := by
        intro i hi
        induction i with
        | zero => rw [h0]
        | succ j ihj =>
          have := hstep j (by omega)
          have := ihj (by omega)
          omega
      have hpred_ok : ∃ x : ℕ, predNode L k = Part.some x ∧
          (x = a ∨ KleeneLt x a ∨ ∃ t, x = succIter a t) := by
        unfold predNode
        by_cases hk2 : k % 2 = 0
        · rw [if_pos hk2]
          exact ⟨succIter a (L.getD (k / 2) 0), rfl, Or.inr (Or.inr ⟨_, rfl⟩)⟩
        · rw [if_neg hk2]
          let j := k / 2
          have hj_le : j.unpair.1 + 1 ≤ k := by
            have := Nat.unpair_left_le j; omega
          let t := L.getD (j.unpair.1 + 1) 0
          have ht2 : 2 ≤ t := hL_ge2 _ hj_le
          have hO_t : KleeneO (succIter a t) := succIter_mem_O hg.1 t
          have hne1 : succIter a t ≠ 1 := ne_of_gt (succIter_gt_one hg.1 (by omega))
          obtain ⟨hdom_t, hspec_t⟩ := isUniformPredEnum_gStd.2 _ hO_t hne1
          let x := (gStd (succIter a t) j.unpair.2).get (hdom_t j.unpair.2)
          have hx : gStd (succIter a t) j.unpair.2 = Part.some x :=
            Part.eq_some_iff.mpr (Part.get_mem (hdom_t j.unpair.2))
          have hxlt : KleeneLt x (succIter a t) := (hspec_t x).mpr ⟨j.unpair.2, hx⟩
          rcases lt_succIter_imp hg.1 t hxlt with hxa | hxa | ⟨s, _, hxs⟩
          · exact ⟨x, hx, Or.inl hxa⟩
          · exact ⟨x, hx, Or.inr (Or.inl hxa)⟩
          · exact ⟨x, hx, Or.inr (Or.inr ⟨s, hxs⟩)⟩
      obtain ⟨x, hx, hx_cls⟩ := hpred_ok
      have hxO : KleeneO x := by
        rcases hx_cls with rfl | hlt | ⟨t, rfl⟩
        · exact hg.1
        · exact kleeneO_of_lt_left hlt
        · exact succIter_mem_O hg.1 t
      have hne_f : hStarFn x ≠ f := havoid x hx_cls
      have hex_m : ∃ m : ℕ, hStarFn x m ≠ f m := by
        by_contra hall; push Not at hall; exact hne_f (funext hall)
      have hfw_dom : (findWit x).Dom := by
        unfold findWit
        refine Nat.rfind_dom.mpr ?_
        obtain ⟨m, hm⟩ := hex_m
        refine ⟨m, ?_, fun {j} _ => ?_⟩
        · rw [hStarCode_total_and_spec.1 x hxO m]; simp [hm]
        · rw [hStarCode_total_and_spec.1 x hxO j]; exact trivial
      let w := (findWit x).get hfw_dom
      have hw : findWit x = Part.some w := Part.eq_some_iff.mpr (Part.get_mem hfw_dom)
      let L' := L ++ [L.getD k 0 + 3 + Nat.pair (f k) w]
      have htL' : tListPart (k + 1) = Part.some L' := by
        change (tListPart k).bind (fun M => stepList M k) = Part.some L'
        rw [hL, Part.bind_some]
        simp [stepList, hx, hw, L']
      have hget_old : ∀ i ≤ k, L'.getD i 0 = L.getD i 0 := fun i hi => by
        have hlt : i < L.length := by omega
        simp [L', List.getD, List.getElem?_append_left hlt]
      have hget_new : L'.getD (k + 1) 0 = L.getD k 0 + 3 + Nat.pair (f k) w := by
        have hidx : k + 1 = L.length := by omega
        simp [L', List.getD, hidx]
      refine ⟨L', htL', by simp [L', hlen], by rw [hget_old 0 (by omega), h0], ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hik
        · rw [hget_old (i + 1) (by omega), hget_old i (by omega)]
          exact hstep i hlt
        · rw [hik, hget_new, hget_old k (le_refl _)]; omega
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hi) with hlt | rfl
        · rw [hget_old i (by omega)]; exact hpref i (by omega)
        · rw [htL']; rfl
  -- Extract total sequences tSeq and φ
  let tSeq (n : ℕ) : ℕ := (htList_spec n).choose.getD n 0
  let φ (n : ℕ) : ℕ := succIter a (tSeq n)
  have htList_get : ∀ n i, i ≤ n → (htList_spec n).choose.getD i 0 = tSeq i := by
    intro n i hi
    have h1 := (htList_spec n).choose_spec.2.2.2.2 i hi
    have h2 := (htList_spec i).choose_spec.1
    rw [h2, Part.map_some] at h1
    exact (Part.some_injective h1).symm
  have htSeq0 : tSeq 0 = 2 := (htList_spec 0).choose_spec.2.2.1
  have htSeq_step : ∀ k, tSeq (k + 1) ≥ tSeq k + 3 := fun k => by
    have h1 := (htList_spec (k + 1)).choose_spec.2.2.2.1 k (Nat.lt_succ_self k)
    rw [htList_get (k + 1) (k + 1) (le_refl _), htList_get (k + 1) k (Nat.le_succ k)] at h1
    exact h1
  have htSeq_ge2 : ∀ k, 2 ≤ tSeq k := fun k => by
    induction k with
    | zero => rw [htSeq0]
    | succ m ih => have := htSeq_step m; omega
  have hφ_eval : ∀ n, (Code.ofNatCode c).eval n = Part.some (φ n) := fun n => by
    rw [hc_eval n]
    dsimp only [phiPart, φ, tSeq]
    conv_lhs => rw [(htList_spec n).choose_spec.1]
    exact Part.map_some _ _
  have hφ_mono : ∀ n, KleeneLt (φ n) (φ (n + 1)) := fun n =>
    succIter_lt_of_lt hg.1 (by have := htSeq_step n; omega)
  let e : ℕ := 3 * 5 ^ c
  have heO : KleeneO e := kleeneO_lim φ hφ_eval (succIter_mem_O hg.1 (tSeq 0)) hφ_mono
  have he_above : ∀ t : ℕ, KleeneLt (succIter a t) e := fun t => by
    have hle : t < tSeq t := by
      induction t with
      | zero => rw [htSeq0]; norm_num
      | succ m ih => have := htSeq_step m; omega
    exact KleeneLt.trans (succIter_lt_of_lt hg.1 hle)
      (kleeneLt_lim φ hφ_eval (succIter_mem_O hg.1 (tSeq 0)) hφ_mono t)
  -- Check exact evaluation of gStd e and H e = f
  obtain ⟨ge, hge, hHe⟩ := hStarCode_total_and_spec.2.2 e heO (three_mul_five_pow_ne_one c)
  have hge_even : ∀ k, ge (2 * k) = φ k := fun k =>
    Part.some_injective ((hge (2 * k)).symm.trans ((gStd_lim_even c k).trans (hφ_eval k)))
  have hge_odd : ∀ k,
      gStd (φ (k.unpair.1 + 1)) k.unpair.2 = Part.some (ge (2 * k + 1)) := fun k => by
    have := (hge (2 * k + 1)).symm.trans (gStd_lim_odd c k)
    rw [hφ_eval (k.unpair.1 + 1), Part.bind_some] at this
    exact this.symm
  have hge_eq_pred : ∀ k, predNode (htList_spec k).choose k = Part.some (ge k) := fun k => by
    unfold predNode
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hev : (j + j) % 2 = 0 := by omega
      have hdiv : (j + j) / 2 = j := by omega
      rw [if_pos hev, hdiv, htList_get (j + j) j (by omega),
        show j + j = 2 * j by omega, hge_even j]
    · have hodd : ¬ ((2 * j + 1) % 2 = 0) := by omega
      have hdiv : (2 * j + 1) / 2 = j := by omega
      have hjle : j.unpair.1 + 1 ≤ 2 * j + 1 := by have := Nat.unpair_left_le j; omega
      rw [if_neg hodd, hdiv]
      dsimp only
      rw [htList_get (2 * j + 1) (j.unpair.1 + 1) hjle]
      exact hge_odd j
  -- Extract exact relation tSeq (k + 1) = tSeq k + 3 + Nat.pair (f k) (w k)
  have hwit_spec : ∀ k : ℕ, ∃ w : ℕ,
      tSeq (k + 1) = tSeq k + 3 + Nat.pair (f k) w ∧ hStarFn (ge k) w ≠ f w := by
    intro k
    have hstep_eq := (htList_spec (k + 1)).choose_spec.1
    change (tListPart k).bind (fun M => stepList M k) =
      Part.some (htList_spec (k + 1)).choose at hstep_eq
    rw [(htList_spec k).choose_spec.1, Part.bind_some] at hstep_eq
    simp only [stepList, hge_eq_pred k, Part.bind_some] at hstep_eq
    have hdom_fw : (findWit (ge k)).Dom := by
      have hdom_m : ((findWit (ge k)).map fun w =>
          (htList_spec k).choose ++
            [(htList_spec k).choose.getD k 0 + 3 + Nat.pair (f k) w]).Dom := by
        rw [hstep_eq]; exact trivial
      exact hdom_m
    let w := (findWit (ge k)).get hdom_fw
    have hw_mem : w ∈ findWit (ge k) := Part.get_mem hdom_fw
    have hLw : (htList_spec k).choose ++
        [(htList_spec k).choose.getD k 0 + 3 + Nat.pair (f k) w] =
        (htList_spec (k + 1)).choose := by
      have hw_eq : findWit (ge k) = Part.some w := Part.eq_some_iff.mpr hw_mem
      rw [hw_eq, Part.map_some] at hstep_eq
      exact Part.some_injective hstep_eq
    have hge_k_O : KleeneO (ge k) :=
      kleeneO_of_lt_left
        (((isUniformPredEnum_gStd.2 e heO (three_mul_five_pow_ne_one c)).2 (ge k)).mpr
          ⟨k, hge k⟩)
    have htrue := Nat.rfind_spec hw_mem
    rw [hStarCode_total_and_spec.1 (ge k) hge_k_O w] at htrue
    simp only [Part.map_some, Part.mem_some_iff] at htrue
    have hlen_k := (htList_spec k).choose_spec.2.1
    have htk1 : tSeq (k + 1) = tSeq k + 3 + Nat.pair (f k) w := by
      have := congrArg (fun M : List ℕ => M.getD (k + 1) 0) hLw
      simp only [tSeq]
      rw [← this]
      generalize (htList_spec k).choose = L at hlen_k ⊢
      have hidx : k + 1 = L.length := by omega
      simp [List.getD, hidx]
    exact ⟨w, htk1, of_decide_eq_true htrue.symm⟩
  -- Compute H e = f
  let r : ℕ → Baire := fun n => hStarFn (ge n)
  have hr_even : ∀ k, r (2 * k) 0 = hStarFn (succIter a 2) 0 + (tSeq k - 2) := fun k => by
    change hStarFn (ge (2 * k)) 0 = _
    rw [hge_even k]
    have hge2 := htSeq_ge2 k
    have := isGood_succIter_add hg 2 (tSeq k - 2) (by omega)
    rw [show 2 + (tSeq k - 2) = tSeq k by omega] at this
    exact this
  have ht1_ge5 : 5 ≤ tSeq 1 := by
    have := htSeq_step 0
    rw [htSeq0] at this
    omega
  have hge1 : ge 1 = succIter a (tSeq 1 - 1) := by
    have h := hge_odd 0
    rw [Nat.unpair_zero] at h
    change gStd (φ 1) 0 = Part.some (ge 1) at h
    have hpow : succIter a (tSeq 1) = 2 ^ (succIter a (tSeq 1 - 1)) := by
      cases hts : tSeq 1 with
      | zero => omega
      | succ m => simp [succIter]
    have hgt_pred : 1 < succIter a (tSeq 1 - 1) :=
      succIter_gt_one hg.1 (by omega)
    rw [show φ 1 = 2 ^ (succIter a (tSeq 1 - 1)) from hpow, gStd_succ_zero hgt_pred] at h
    exact (Part.some_injective h).symm
  have hr1_val : r 1 0 = hStarFn (succIter a 2) 0 + (tSeq 1 - 3) := by
    change hStarFn (ge 1) 0 = _
    rw [hge1]
    have := isGood_succIter_add hg 2 (tSeq 1 - 3) (by omega)
    rw [show 2 + (tSeq 1 - 3) = tSeq 1 - 1 by omega] at this
    exact this
  have hr0_val : r 0 0 = hStarFn (succIter a 2) 0 := by
    have hr0 := hr_even 0
    rw [htSeq0] at hr0
    simpa using hr0
  have hr2_val : r 2 0 = hStarFn (succIter a 2) 0 + (tSeq 1 - 2) := by
    have hr2 := hr_even 1
    simpa using hr2
  have hr0_lt_r1 : r 0 0 < r 1 0 := by omega
  have hr2_eq_r1 : r 2 0 = r 1 0 + 1 := by omega
  have hval_r : ∀ k, valOf r k = f k := fun k => by
    obtain ⟨w, hw, _⟩ := hwit_spec k
    unfold valOf
    have h1 := hr_even k
    have h2 := hr_even (k + 1)
    have hge2k := htSeq_ge2 k
    have hdiff : r (2 * (k + 1)) 0 - r (2 * k) 0 - 3 = Nat.pair (f k) w := by omega
    rw [hdiff, Nat.unpair_pair]
  have hstepOk_r : ∀ k, stepOk r k = true := fun k => by
    obtain ⟨w, hw, hne⟩ := hwit_spec k
    have h1 := hr_even k
    have h2 := hr_even (k + 1)
    have hge2k := htSeq_ge2 k
    have hdiff : r (2 * (k + 1)) 0 - r (2 * k) 0 - 3 = Nat.pair (f k) w := by omega
    have hwit_eq : witOf r k = w := by unfold witOf; rw [hdiff, Nat.unpair_pair]
    simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hr0_lt_r1, hr2_eq_r1, by omega⟩, w, by omega, ?_⟩
    rw [hval_r w]
    exact hne
  have hHe_eq_f : hStarFn e = f := by
    rw [hHe]
    funext k
    unfold hFun
    rw [(firstFail_eq_none_iff r (k + 1)).mpr (fun i _ => hstepOk_r i)]
    exact hval_r k
  -- Prove IsGood e
  have hgood_e : IsGood e := by
    have he_gt1 : 1 < e := by
      have : 1 ≤ 5 ^ c := Nat.one_le_pow c 5 (by norm_num)
      omega
    obtain ⟨ge1, hge1', hHe1⟩ := hStarCode_total_and_spec.2.2 (2 ^ e) (kleeneO_succ heO)
      (ne_of_gt (succIter_gt_one heO (t := 1) (by norm_num)))
    have hge1_0 : ge1 0 = e := Part.some_injective ((hge1' 0).symm.trans (gStd_succ_zero he_gt1))
    have hge1_1 : ge1 1 = ge 0 := Part.some_injective
      ((hge1' 1).symm.trans ((gStd_succ_succ he_gt1 0).trans (hge 0)))
    have hge1_2 : ge1 2 = ge 1 := Part.some_injective
      ((hge1' 2).symm.trans ((gStd_succ_succ he_gt1 1).trans (hge 1)))
    have hr1_ne : hStarFn (ge1 2) 0 ≠ hStarFn (ge1 1) 0 + 1 := by
      rw [hge1_1, hge1_2]
      change r 1 0 ≠ r 0 0 + 1
      omega
    have hsf1 : stepOk (fun n => hStarFn (ge1 n)) 0 = false := by
      simp [stepOk, hr1_ne]
    have hH2e : hStarFn (2 ^ e) 0 =
        max (max (hStarFn e 0) (hStarFn (ge 0) 0)) (hStarFn (ge 1) 0) + 1 := by
      rw [congrFun hHe1 0, hFun_zero_of_stepOk_false hsf1, hge1_0, hge1_1, hge1_2]
    have hgt_2e : 1 < 2 ^ e := succIter_gt_one heO (t := 1) (by norm_num)
    obtain ⟨ge2, hge2', hHe2⟩ := hStarCode_total_and_spec.2.2 (2 ^ (2 ^ e))
      (kleeneO_succ (kleeneO_succ heO)) (ne_of_gt (succIter_gt_one heO (t := 2) (by norm_num)))
    have hge2_0 : ge2 0 = 2 ^ e :=
      Part.some_injective ((hge2' 0).symm.trans (gStd_succ_zero hgt_2e))
    have hge2_1 : ge2 1 = e := Part.some_injective
      ((hge2' 1).symm.trans ((gStd_succ_succ hgt_2e 0).trans (gStd_succ_zero he_gt1)))
    have hge2_2 : ge2 2 = ge 0 := Part.some_injective
      ((hge2' 2).symm.trans ((gStd_succ_succ hgt_2e 1).trans
        ((gStd_succ_succ he_gt1 0).trans (hge 0))))
    have hnotlt2 : ¬ (hStarFn (ge2 0) 0 < hStarFn (ge2 1) 0) := by
      rw [hge2_0, hge2_1]; omega
    have hsf2 : stepOk (fun n => hStarFn (ge2 n)) 0 = false := by
      simp [stepOk, hnotlt2]
    have hH4e : hStarFn (2 ^ (2 ^ e)) 0 = hStarFn (2 ^ e) 0 + 1 := by
      rw [congrFun hHe2 0, hFun_zero_of_stepOk_false hsf2, hge2_0, hge2_1, hge2_2]
      rw [max_eq_left (by omega), max_eq_left (by omega)]
    exact isGood_of_two' heO (by change hStarFn e 0 < hStarFn (2 ^ e) 0; omega)
      (by change hStarFn (2 ^ (2 ^ e)) 0 = hStarFn (2 ^ e) 0 + 1; exact hH4e)
  exact ⟨e, heO, hgood_e, he_above, hHe_eq_f⟩

/-- For any `a ∈ 𝒪`, there exists a computable real not equal to `hStarFn x` for any `x ≤_𝒪 a`
or `x = succIter a t`. -/
lemma exists_fresh_computable {a : ℕ} (ha : KleeneO a) :
    ∃ f : Baire, Computable f ∧
      ∀ x : ℕ, (x = a ∨ KleeneLt x a ∨ ∃ t : ℕ, x = succIter a t) → hStarFn x ≠ f := by
  obtain ⟨cCode, hcCode⟩ :=
    Code.exists_code.mp (Partrec.nat_iff.mp (primrec_succIter a).to_comp.partrec)
  let c : ℕ := Code.encodeCode cCode
  have hc_eval : ∀ t, (Code.ofNatCode c).eval t = Part.some (succIter a t) := fun t => by
    have : Code.ofNatCode c = cCode := Denumerable.ofNat_encode cCode
    rw [this, hcCode]; rfl
  let e : ℕ := 3 * 5 ^ c
  have heO : KleeneO e := kleeneO_lim (succIter a) hc_eval ha (succIter_lt_succ ha)
  have hf_comp : Computable (hStarFn e) := by
    refine Partrec.of_eq_tot
      ((Code.eval_part.comp (Computable.const hStarCode)
        (Primrec₂.natPair.to_comp.comp (Computable.const e) Computable.id))) ?_
    intro k
    change hStarFn e k ∈ hStarCode.eval (Nat.pair e k)
    rw [hStarCode_total_and_spec.1 e heO k]
    exact Part.mem_some _
  refine ⟨hStarFn e, hf_comp, ?_⟩
  intro x hx heq
  have hxlt : KleeneLt x e := by
    rcases hx with hxa | hlt | ⟨t, rfl⟩
    · rw [hxa]
      exact kleeneLt_lim (succIter a) hc_eval ha (succIter_lt_succ ha) 0
    · exact KleeneLt.trans hlt (kleeneLt_lim (succIter a) hc_eval ha (succIter_lt_succ ha) 0)
    · exact kleeneLt_lim (succIter a) hc_eval ha (succIter_lt_succ ha) t
  obtain ⟨ge, hge, hHe⟩ := hStarCode_total_and_spec.2.2 e heO (three_mul_five_pow_ne_one c)
  obtain ⟨n, hn⟩ := ((isUniformPredEnum_gStd.2 e heO (three_mul_five_pow_ne_one c)).2 x).mp hxlt
  have hgen : ge n = x := Part.some_injective ((hge n).symm.trans hn)
  exact hFun_isDiag (fun m => hStarFn (ge m)) n (by rw [← hHe, hgen, heq])

theorem conjunct1 :
    ∃ (g : ℕ → ℕ →. ℕ) (h : (ℕ → Baire) → Baire) (H : ℕ → Baire) (P : Set ℕ),
      IsUniformPredEnum g ∧ IsComputableDiag h ∧ IsHStar g h H ∧
      IsUniformlyComputableOnO H ∧ IsMaximalPath P ∧
      ∀ r : Baire, Computable r → ∃! e : ℕ, e ∈ P ∧ H e = r := by
  classical
  have hne : Nonempty {r : Baire // Computable r} := ⟨⟨fun _ => 0, Computable.const 0⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat {r : Baire // Computable r}
  let nextStage (s : ℕ) (cur : {a : ℕ // IsGood a}) : {a : ℕ // IsGood a} :=
    if hhit : ∃ x : ℕ, (x = cur.1 ∨ KleeneLt x cur.1 ∨ ∃ t, x = succIter cur.1 t) ∧
        hStarFn x = (enum s).1 then
      let fFresh := (exists_fresh_computable cur.2.1).choose
      let hfFresh := (exists_fresh_computable cur.2.1).choose_spec
      let enc := exists_limit_encoder cur.2 hfFresh.1 hfFresh.2
      ⟨enc.choose, enc.choose_spec.2.1⟩
    else
      let enc := exists_limit_encoder cur.2 (enum s).2 (fun x hx heq => hhit ⟨x, hx, heq⟩)
      ⟨enc.choose, enc.choose_spec.2.1⟩
  let stage : ℕ → {a : ℕ // IsGood a} :=
    Nat.rec ⟨1, isGood_one⟩ (fun s cur => nextStage s cur)
  have hstage_above : ∀ s t : ℕ, KleeneLt (succIter (stage s).1 t) (stage (s + 1)).1 := by
    intro s t
    change KleeneLt (succIter (stage s).1 t) (nextStage s (stage s)).1
    dsimp only [nextStage]
    split_ifs with hhit
    · exact (exists_limit_encoder (stage s).2
        (exists_fresh_computable (stage s).2.1).choose_spec.1
        (exists_fresh_computable (stage s).2.1).choose_spec.2).choose_spec.2.2.1 t
    · exact (exists_limit_encoder (stage s).2 (enum s).2
        (fun x hx heq => hhit ⟨x, hx, heq⟩)).choose_spec.2.2.1 t
  have hstage_lt : ∀ s : ℕ, KleeneLt (stage s).1 (stage (s + 1)).1 := fun s =>
    hstage_above s 0
  have hstage_mono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ →
      (stage s₁).1 = (stage s₂).1 ∨ KleeneLt (stage s₁).1 (stage s₂).1 := by
    intro s₁ s₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (kleeneLt_mono_seq hstage_lt hlt)
  have hstage_hits : ∀ s : ℕ, ∃ x : ℕ,
      (x = (stage (s + 1)).1 ∨ KleeneLt x (stage (s + 1)).1) ∧ hStarFn x = (enum s).1 := by
    intro s
    by_cases hhit : ∃ x : ℕ, (x = (stage s).1 ∨ KleeneLt x (stage s).1 ∨
        ∃ t, x = succIter (stage s).1 t) ∧ hStarFn x = (enum s).1
    · obtain ⟨x, hx, hHx⟩ := hhit
      refine ⟨x, Or.inr ?_, hHx⟩
      rcases hx with rfl | hlt | ⟨t, rfl⟩
      · exact hstage_lt s
      · exact KleeneLt.trans hlt (hstage_lt s)
      · exact hstage_above s t
    · refine ⟨(stage (s + 1)).1, Or.inl rfl, ?_⟩
      change hStarFn (nextStage s (stage s)).1 = (enum s).1
      dsimp only [nextStage]
      rw [dif_neg hhit]
      exact (exists_limit_encoder (stage s).2 (enum s).2
        (fun x hx heq => hhit ⟨x, hx, heq⟩)).choose_spec.2.2.2
  let P : Set ℕ := {x | ∃ s : ℕ, x = (stage s).1 ∨ KleeneLt x (stage s).1}
  have hP_path : IsPath P := by
    refine ⟨?_, ⟨0, Or.inl rfl⟩, ?_, ?_⟩
    · rintro x ⟨s, rfl | hlt⟩
      · exact (stage s).2.1
      · exact kleeneO_of_lt_left hlt
    · rintro a b ⟨s, rfl | hlt⟩ hab
      · exact ⟨s, Or.inr hab⟩
      · exact ⟨s, Or.inr (KleeneLt.trans hab hlt)⟩
    · rintro a ⟨s₁, ha⟩ b ⟨s₂, hb⟩
      let s := max s₁ s₂
      have ha' : a = (stage s).1 ∨ KleeneLt a (stage s).1 := by
        rcases hstage_mono (le_max_left s₁ s₂) with heq | hlt
        · rwa [← heq]
        · rcases ha with rfl | h1
          · exact Or.inr hlt
          · exact Or.inr (KleeneLt.trans h1 hlt)
      have hb' : b = (stage s).1 ∨ KleeneLt b (stage s).1 := by
        rcases hstage_mono (le_max_right s₁ s₂) with heq | hlt
        · rwa [← heq]
        · rcases hb with rfl | h2
          · exact Or.inr hlt
          · exact Or.inr (KleeneLt.trans h2 hlt)
      exact kleeneLt_linear_below (stage s).2.1 a b ha' hb'
  have hdiag_lt : ∀ {x y : ℕ}, KleeneLt x y → hStarFn x ≠ hStarFn y := by
    intro x y hxy heq
    have hyO := kleeneO_of_lt_right hxy
    have hyne1 := kleeneLt_ne_one hxy
    obtain ⟨ge, hge, hHy⟩ := hStarCode_total_and_spec.2.2 y hyO hyne1
    obtain ⟨n, hn⟩ := ((isUniformPredEnum_gStd.2 y hyO hyne1).2 x).mp hxy
    have hgen : ge n = x := Part.some_injective ((hge n).symm.trans hn)
    exact hFun_isDiag (fun m => hStarFn (ge m)) n (by rw [← hHy, hgen, heq])
  have hbij : ∀ r : Baire, Computable r → ∃! e : ℕ, e ∈ P ∧ hStarFn e = r := by
    intro r hr
    obtain ⟨s, hs⟩ := henum ⟨r, hr⟩
    obtain ⟨x, hx, hHx⟩ := hstage_hits s
    refine ⟨x, ⟨⟨s + 1, hx⟩, hHx.trans (congrArg Subtype.val hs)⟩, ?_⟩
    rintro y ⟨hyP, hHy⟩
    rcases hP_path.2.2.2 y hyP x ⟨s + 1, hx⟩ with rfl | hlt | hgt
    · rfl
    · exact absurd (hHy.trans (hHx.trans (congrArg Subtype.val hs)).symm) (hdiag_lt hlt)
    · exact absurd ((hHx.trans (congrArg Subtype.val hs)).trans hHy.symm) (hdiag_lt hgt)
  have hP_max : IsMaximalPath P := by
    refine ⟨hP_path, ?_⟩
    rintro ⟨e, heO, hbound⟩
    have hcomp_e : Computable (hStarFn e) := by
      refine Partrec.of_eq_tot
        (Code.eval_part.comp (Computable.const hStarCode)
          (Primrec₂.natPair.to_comp.comp (Computable.const e) Computable.id)) ?_
      intro k
      change hStarFn e k ∈ hStarCode.eval (Nat.pair e k)
      rw [hStarCode_total_and_spec.1 e heO k]
      exact Part.mem_some _
    obtain ⟨x, ⟨hxP, hHx⟩, _⟩ := hbij (hStarFn e) hcomp_e
    exact hdiag_lt (hbound x hxP) hHx
  exact ⟨gStd, hFun, hStarFn, P, isUniformPredEnum_gStd, isComputableDiag_hFun,
    hStarCode_total_and_spec.2, isUniformlyComputableOnO_hStarFn, hP_max, hbij⟩

end Proof476597

theorem OMA.solution : type_of% @OMA.S_mo_476597.main :=
  ⟨Proof476597.conjunct1, Proof476597.conjunct2⟩
