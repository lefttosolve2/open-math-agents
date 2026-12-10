import OMAStatements.S_mo_302342
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
-- The finite counting and entropy estimates below are by @seionwon.
-- uses note #2152387
-- Source: https://github.com/seionwon/open-math-agents/blob/e31d2e0b64a8f72245ab08abdb9f3bbf8ca1fa65/lean/RunEntropy.lean
-- The selector at the catalogue threshold and the asymptotic conversion are proved below.

/-! Finite entropy estimates for MO 302342. Credit: @seionwon.
All logarithms in the general counting bounds are natural. Dividing by log 2
gives bits. The estimates allow arbitrary tie-breaking and a bad event. -/

open Finset Real
open scoped BigOperators Classical

namespace RunEntropy

theorem point_lower {p q g δ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hqp : q ≤ p) (hcap : q ≤ δ) (hg : 0 < g) (hd : 0 < δ) :
    q * log (g/δ) ≤ -(p * log p) + g*p - q := by
  by_cases hq0 : q = 0
  · subst q
    have hneg := Real.log_nonpos hp hp1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp hneg, mul_nonneg hg.le hp]
  have hq' := lt_of_le_of_ne hq (Ne.symm hq0)
  have hp' := hq'.trans_le hqp
  have hlog : log (g*p/δ) ≤ log (g*p/q) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hq' hcap
  have j := Real.log_le_sub_one_of_pos (show 0 < g*p/q by positivity)
  have mult := mul_le_mul_of_nonneg_left (hlog.trans j) hq
  have eq : q * (g*p/q-1) = g*p-q := by field_simp
  rw [eq,Real.log_div (by positivity) hd.ne', Real.log_mul hg.ne' hp'.ne'] at mult
  rw [Real.log_div hg.ne' hd.ne']
  have hpq : (p-q) * log p ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hqp) (Real.log_nonpos hp hp1)
  linarith only [mult, hpq, mul_add q (log g) (log p), mul_sub q (log g + log p) (log δ),
    mul_sub q (log g) (log δ), sub_mul p q (log p)]

theorem entropy_fiber_lower {α : Type*} [Fintype α] (p q : α → ℝ) {g δ : ℝ}
    (hn : ∑ i, p i = 1) (hgood : ∑ i, q i = g) (hg : 0 < g) (hd : 0 < δ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hqp : ∀ i, q i ≤ p i) (cap : ∀ i, q i ≤ δ) :
    g*log (g/δ) ≤ ∑ i, -(p i * log (p i)) := by
  have hp1 (i : α) : p i ≤ 1 := hn ▸ Finset.single_le_sum (fun a _ => hp a) (Finset.mem_univ i)
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    point_lower (hp i) (hp1 i) (hq i) (hqp i) (cap i) hg hd)
  simpa only [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    hn,hgood,mul_one,add_sub_cancel_right] using h

theorem entropy_finite_upper {α : Type*} [Fintype α] (S : Finset α) (p : α → ℝ)
    (hn : ∑ i, p i = 1) (hp : ∀ i, 0 ≤ p i) (hs : ∀ i ∉ S, p i = 0) :
    ∑ i, -(p i * log (p i)) ≤ log S.card := by
  classical
  have hsum : ∑ i ∈ S, p i = 1 := by
    rw [← hn]
    exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hs i hi
  have hM : 0 < (S.card:ℝ) := by
    by_contra! h
    have hz : S = ∅ := by
      apply Finset.card_eq_zero.mp
      exact_mod_cast (le_antisymm h (by positivity) : (S.card:ℝ) = 0)
    simp [hz] at hsum
  have term (i : α) : -(p i * log (p i)) ≤ p i * log S.card + 1/S.card - p i := by
    by_cases hn0 : p i = 0
    · simp [hn0, hM.le]
    have hi := lt_of_le_of_ne (hp i) (Ne.symm hn0)
    have ppos : 0 < (S.card:ℝ)*p i := by positivity
    have b := Real.log_le_sub_one_of_pos (show 0 < ((S.card:ℝ)*p i)⁻¹ by positivity)
    rw [Real.log_inv,Real.log_mul hM.ne' hi.ne'] at b
    have b' := mul_le_mul_of_nonneg_left b hi.le
    have hh : p i * (((S.card:ℝ)*p i)⁻¹-1) = 1/S.card-p i := by field_simp
    rw [hh] at b'
    linarith only [b', mul_neg (p i) (log S.card+log (p i)), mul_add (p i) (log S.card) (log (p i))]
  calc ∑ i, -(p i * log (p i)) = ∑ i ∈ S, -(p i * log (p i)) := by
         symm
         exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hs i hi])
       _ ≤ _ := Finset.sum_le_sum fun i _ => term i
       _ = log S.card := by
         rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hsum,one_mul]
         simp [nsmul_eq_mul, hM.ne']

/-- Binary words matching a prescribed mask, with every other bit free. -/
noncomputable def masked {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) (v : α → Bool) :
    Finset (α → Bool) := Fintype.piFinset fun i => if i ∈ A then {v i} else univ

theorem mem_masked {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) (v w : α → Bool) :
    w ∈ masked A v ↔ ∀ i ∈ A, w i = v i := by
  classical
  simp only [masked,Fintype.mem_piFinset]
  constructor
  · intro h i hi
    simpa [hi] using h i
  · intro h i
    by_cases hi : i ∈ A <;> simp [hi,h]

theorem card_masked {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) (v : α → Bool) :
    (masked A v).card = 2^(Fintype.card α - A.card) := by
  classical
  rw [masked,Fintype.card_piFinset]
  simp only [apply_ite Finset.card,card_singleton,card_univ,Fintype.card_bool]
  rw [Finset.prod_ite]
  simp [← Finset.sdiff_eq_filter,Finset.card_sdiff_of_subset (Finset.subset_univ A)]

variable {n : ℕ} [NeZero n]

def block (t : ℕ) (i : ZMod n) : Finset (ZMod n) :=
  (range (t+1)).image fun a : ℕ => i + (a:ZMod n)

def marker (i : ZMod n) (z : ZMod n) : Bool := decide (z=i)

def marked (t : ℕ) (w : ZMod n → Bool) (i : ZMod n) : Prop :=
  w i = true ∧ ∀ a : ℕ, 0 < a → a ≤ t → w (i+a) = false

omit [NeZero n] in
theorem offsets_injective (t : ℕ) (ht : t < n) (i : ZMod n) :
    Set.InjOn (fun a : ℕ => i+(a:ZMod n)) (↑(range (t+1)) : Set ℕ) := by
  intro a ha b hb heq
  have hab := congrArg ZMod.val (add_left_cancel heq)
  have av : a < n := (Nat.lt_succ_iff.mp (mem_range.mp ha)).trans_lt ht
  have bv : b < n := (Nat.lt_succ_iff.mp (mem_range.mp hb)).trans_lt ht
  simpa only [ZMod.val_natCast_of_lt av,ZMod.val_natCast_of_lt bv] using hab

omit [NeZero n] in
theorem card_block (t : ℕ) (ht : t < n) (i : ZMod n) : (block t i).card = t+1 := by
  rw [block, Finset.card_image_of_injOn (offsets_injective t ht i),card_range]

omit [NeZero n] in
theorem mem_block_self (t : ℕ) (i : ZMod n) : i ∈ block t i :=
  Finset.mem_image.mpr ⟨0,by simp,by simp⟩

theorem marked_iff_masked (t : ℕ) (ht : t < n) (w : ZMod n → Bool) (i : ZMod n) :
    marked t w i ↔ w ∈ masked (block t i) (marker i) := by
  rw [mem_masked]
  constructor
  · rintro ⟨hw,ha⟩ z hz
    obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp hz
    by_cases ha0 : a=0
    · simp [ha0,marker,hw]
    have hneq : i+(a:ZMod n) ≠ i := by
      intro he
      apply ha0
      exact offsets_injective t ht i h (by simp) (by simpa using he : i+(a:ZMod n)=i+((0:ℕ):ZMod n))
    simp [marker,hneq,ha a (Nat.pos_of_ne_zero ha0) (Nat.lt_succ_iff.mp (mem_range.mp h))]
  · intro h
    refine ⟨by simpa [marker] using h i (mem_block_self t i), ?_⟩
    intro a ha hb
    have hmem : a ∈ range (t+1) := mem_range.mpr (by omega)
    have hneq : i+(a:ZMod n) ≠ i := by
      intro he
      have := offsets_injective t ht i hmem (by simp) (by simpa using he : i+(a:ZMod n)=i+((0:ℕ):ZMod n))
      omega
    simpa [marker,hneq] using h _ (Finset.mem_image.mpr ⟨a,hmem,rfl⟩)

omit [NeZero n] in
theorem marked_separated (t : ℕ) (w : ZMod n → Bool) (i j : ZMod n) (hne : i ≠ j)
    (hi : marked t w i) (hj : marked t w j) : Disjoint (block t i) (block t j) := by
  apply Finset.disjoint_left.mpr
  intro z hzi hzj
  obtain ⟨a,ha,ia⟩ := Finset.mem_image.mp hzi
  obtain ⟨b,hb,jb⟩ := Finset.mem_image.mp hzj
  have hav := mem_range.mp ha
  have hbv := mem_range.mp hb
  have step {x y : ZMod n} {u v : ℕ} (hxy : x ≠ y) (hx : marked t w x) (hy : marked t w y)
      (hvu : v ≤ u) (hut : u ≤ t) (he : x+(u:ZMod n)=y+v) : False := by
    have eq : x+((u-v:ℕ):ZMod n)=y := by rw [Nat.cast_sub hvu]; linear_combination he
    have hpos : 0 < u-v := by
      by_contra! hz
      have sz : u-v=0 := by omega
      simp [sz] at eq
      exact hxy eq
    have hh := hx.2 (u-v) hpos (by omega)
    rw [eq,hy.1] at hh
    exact Bool.noConfusion hh
  rcases le_total a b with hab|hba
  · exact step hne.symm hj hi hab (by omega) (jb.trans ia.symm)
  · exact step hne hi hj hba (by omega) (ia.trans jb.symm)

omit [NeZero n] in
theorem exactly_fits {t : ℕ} (ht : t<n) (U : Finset (ZMod n)) (w : ZMod n → Bool)
    (hm : ∀ i ∈ U, marked t w i) :
    (U.biUnion (block t)).card = U.card*(t+1) := by
  rw [Finset.card_biUnion]
  · simp [card_block t ht]
  · intro i hi j hj hij
    exact marked_separated t w i j hij (hm i hi) (hm j hj)

theorem fixed_markers_count {t : ℕ} (ht : t<n) (U : Finset (ZMod n)) :
    (Finset.univ.filter fun w : ZMod n → Bool => ∀ i ∈ U, marked t w i).card ≤ 2^(n - U.card*(t+1)) := by
  classical
  let E := Finset.univ.filter fun w : ZMod n → Bool => ∀ i ∈ U, marked t w i
  change E.card ≤ _
  by_cases he : E.Nonempty
  · obtain ⟨v,hv⟩ := he
    have hv' := (Finset.mem_filter.mp hv).2
    have sub : E ⊆ masked (U.biUnion (block t)) v := by
      intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      apply (mem_masked _ _ _).mpr
      intro z hz
      obtain ⟨i,hi,hzi⟩ := Finset.mem_biUnion.mp hz
      have h1 := (mem_masked _ _ _).mp ((marked_iff_masked t ht w i).mp (hw' i hi)) z hzi
      have h2 := (mem_masked _ _ _).mp ((marked_iff_masked t ht v i).mp (hv' i hi)) z hzi
      exact h1.trans h2.symm
    apply (Finset.card_le_card sub).trans
    rw [card_masked,exactly_fits ht U v hv',ZMod.card]
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem one_marker_count {t : ℕ} (ht : t<n) (i : ZMod n) :
    (univ.filter fun w : ZMod n → Bool => marked t w i).card = 2^(n-(t+1)) := by
  have : (univ.filter fun w : ZMod n → Bool => marked t w i) = masked (block t i) (marker i) := by
    ext w
    simp [marked_iff_masked t ht]
  rw [this,card_masked,card_block t ht,ZMod.card]

theorem pair_marker_count {t : ℕ} (ht : t<n) {i j : ZMod n} (hij : i ≠ j) :
    (univ.filter fun w : ZMod n → Bool => marked t w i ∧ marked t w j).card ≤ 2^(n-2*(t+1)) := by
  simpa [hij] using fixed_markers_count ht ({i,j}:Finset (ZMod n))

/-- Fixed-cardinality unordered outputs give at most log(choose(n,m)) nats. -/
theorem entropy_set_upper {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ)
    (p : Finset α → ℝ) (hn : ∑ s, p s = 1) (hp : ∀ s, 0 ≤ p s)
    (hm : ∀ s, s.card ≠ m → p s = 0) :
    ∑ s, -(p s * log (p s)) ≤ log ((Fintype.card α).choose m) := by
  apply (entropy_finite_upper (univ.powersetCard m) p hn hp _).trans_eq
  · simp [card_powersetCard]
  · intro s hs
    apply hm s
    simpa using hs

noncomputable def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_sum {α : Type*} [Fintype α] (P : α → Prop) :
    ∑ x, flag (P x) = ((univ.filter P).card : ℝ) := by simp [flag]

theorem flag_mul (P Q : Prop) : flag P * flag Q = flag (P ∧ Q) := by
  by_cases p : P <;> by_cases q : Q <;> simp [flag,p,q]

noncomputable def hits (t : ℕ) (w : ZMod n → Bool) : ℝ := ∑ i, flag (marked t w i)

theorem sum_hits {t : ℕ} (ht : t<n) :
    (∑ w : ZMod n → Bool, hits t w) = n * (2:ℝ)^(n-(t+1)) := by
  unfold hits
  rw [sum_comm]
  simp only [flag_sum,one_marker_count ht,Nat.cast_pow,Nat.cast_ofNat,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul]

theorem sum_hits_sq {t : ℕ} (ht : t<n) :
    (∑ w : ZMod n → Bool, (hits t w)^2) ≤ n*(2:ℝ)^(n-(t+1)) + n^2*(2:ℝ)^(n-2*(t+1)) := by
  let A : ℝ := 2^(n-(t+1))
  let B : ℝ := 2^(n-2*(t+1))
  have vertex (i j : ZMod n) : (∑ w, flag (marked t w i) * flag (marked t w j)) ≤
      (if i=j then A else 0) + B := by
    simp only [flag_mul,flag_sum]
    by_cases h : i=j
    · subst j
      simp [A, B,one_marker_count ht]
    · simp only [if_neg h,zero_add]
      dsimp [B]
      have hh := Nat.cast_le (α:=ℝ) |>.mpr (pair_marker_count ht h)
      simp only [Nat.cast_pow,Nat.cast_ofNat] at hh
      apply le_trans _ hh
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro w hw
      simpa only [Finset.mem_filter] using hw
  have expand (w : ZMod n → Bool) : (hits t w)^2 =
      ∑ i, ∑ j, flag (marked t w i)*flag (marked t w j) := by
    simp only [hits,pow_two,Finset.sum_mul,Finset.mul_sum]
    exact sum_comm
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ = ∑ i, ∑ j, ∑ w, flag (marked t w i)*flag (marked t w j) :=
      sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ i : ZMod n, ∑ j : ZMod n, ((if i=j then A else 0)+B) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => vertex i j
    _ = _ := by simp [A,B,Finset.sum_add_distrib,nsmul_eq_mul,ZMod.card]; ring

theorem word_count : Fintype.card (ZMod n → Bool) = 2^n := by simp [ZMod.card]

theorem centered_hits {t : ℕ} (ht : 2*(t+1) ≤ n) :
    let μ := (n:ℝ)/2^(t+1)
    (∑ w : ZMod n → Bool, (hits t w-μ)^2) ≤ μ*(2:ℝ)^n := by
  intro μ
  have ht' : t < n := by omega
  have a : (2:ℝ)^(n-(t+1))*2^(t+1) = 2^n := by rw [← pow_add]; congr 1; omega
  have b : (2:ℝ)^(n-2*(t+1))*(2^(t+1))^2 = 2^n := by rw [← pow_mul,← pow_add]; congr 1; omega
  have h1 : (∑ w : ZMod n → Bool, hits t w) = μ*2^n := by
    rw [sum_hits ht',← a]
    dsimp [μ]
    field_simp
  have h2 : (∑ w : ZMod n → Bool, (hits t w)^2) ≤ (μ+μ^2)*2^n := by
    apply (sum_hits_sq ht').trans_eq
    dsimp [μ]
    rw [add_mul]
    congr 1
    · rw [← a]; field_simp
    · rw [← b]; field_simp
  have term (w : ZMod n → Bool) : (hits t w-μ)^2 = (hits t w)^2-2*μ*hits t w+μ^2 := by ring
  simp_rw [term]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,h1,sum_const,card_univ,word_count]
  simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  nlinarith only [h2]

theorem too_few {t : ℕ} (ht : 2*(t+1) ≤ n) :
    let μ := (n:ℝ)/2^(t+1)
    ((univ.filter fun w : ZMod n → Bool => hits t w < μ/2).card : ℝ) / (2^n) ≤ 4/μ := by
  intro μ
  have hμ : 0 < μ := by dsimp [μ]; exact div_pos (Nat.cast_pos.mpr (NeZero.pos _)) (by positivity)
  have hs (w : ZMod n → Bool) : (μ/2)^2 * flag (hits t w < μ/2) ≤ (hits t w-μ)^2 := by
    by_cases h : hits t w < μ/2
    · rw [flag,if_pos h,mul_one]
      nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr h) (show hits t w - 3*μ/2 < 0 by linarith)]
    · simp [flag,h,sq_nonneg]
  have bound := (Finset.sum_le_sum (s:=univ) fun w _ => hs w).trans (centered_hits ht)
  rw [← Finset.mul_sum,flag_sum] at bound
  apply (div_le_div_iff₀ (by positivity) hμ).mpr
  let M : ℝ := ((univ.filter fun w : ZMod n → Bool => hits t w < μ/2).card : ℝ)
  change (μ/2)^2*M ≤ μ*(2:ℝ)^n at bound
  change M*μ ≤ 4*(2:ℝ)^n
  apply (mul_le_mul_iff_right₀ hμ).mp
  nlinarith only [bound]

/-- Counting collisions in fibers of a uniform finite experiment. -/
theorem fibers_card {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α) (f : α → β) :
    ∑ b : β, (s.filter (fun a => f a=b)).card = s.card :=
  (Finset.card_eq_sum_card_fiberwise (f:=f) (t:=univ) (fun _ _ => mem_univ _)).symm

noncomputable def prob {α β : Type*} [Fintype α] [DecidableEq β] (G : Finset α)
    (f : α → β) (b : β) : ℝ := ((G.filter fun a => f a = b).card : ℝ)/(Fintype.card α)

theorem sum_prob {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (G : Finset α) (f : α → β) : ∑ b, prob G f b = G.card/(Fintype.card α:ℝ) := by
  unfold prob
  rw [← Finset.sum_div,← Nat.cast_sum,fibers_card]

theorem uniform_entropy_lower {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β]
    (G : Finset α) (hg : G.Nonempty) (f : α → β) {K : ℕ} (hK : 0<K)
    (bound : ∀ b, (G.filter fun a => f a=b).card ≤ K) :
    (G.card / (Fintype.card α:ℝ)) * log ((G.card:ℝ)/K) ≤ ∑ b, -(prob univ f b * log (prob univ f b)) := by
  let N : ℝ := Fintype.card α
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hcap : 0 < (K:ℝ) := by exact_mod_cast hK
  have hG : 0 < (G.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hg
  have eg := entropy_fiber_lower (prob univ f) (prob G f) (g:=(G.card:ℝ)/N) (δ:=(K:ℝ)/N)
    (by rw [sum_prob,card_univ,div_self hN.ne']) (sum_prob G f) (div_pos hG hN)
    (div_pos hcap hN) (fun _ => by unfold prob; positivity) (fun _ => by unfold prob; positivity)
    (fun b => by
      apply div_le_div_of_nonneg_right _ hN.le
      exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter (fun a => f a=b)
        (Finset.subset_univ G))))
    (fun b => div_le_div_of_nonneg_right (Nat.cast_le.mpr (bound b)) hN.le)
  simpa only [div_div_div_cancel_right₀ hN.ne'] using eg

end RunEntropy

namespace CyclicLocationEntropy
open Finset Real OMA.S_mo_302342
open scoped BigOperators Classical Fin.CommRing Fin.NatCast

theorem probability_eq {n : ℕ} (f : (Fin n → Bool) → Finset (Fin n)) (s : Finset (Fin n)) :
    probability f s = RunEntropy.prob univ f s := by
  simp [probability, RunEntropy.prob, Fintype.card_pi_const]

theorem entropy_eq {n : ℕ} (f : (Fin n → Bool) → Finset (Fin n)) :
    entropy f = (∑ s, -(RunEntropy.prob univ f s * log (RunEntropy.prob univ f s))) / log 2 := by
  unfold entropy
  simp only [probability_eq, Real.logb]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem upper (n k : ℕ) (f : (Fin n → Bool) → Finset (Fin n)) (hc : ∀ w, (f w).card = k) :
    entropy f ≤ Real.logb 2 (n.choose k : ℝ) := by
  rw [entropy_eq, Real.logb]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (RunEntropy.entropy_set_upper k (RunEntropy.prob univ f) _ _ _).trans_eq
  · simp
  · rw [RunEntropy.sum_prob, card_univ, div_self]
    positivity
  · intro s
    unfold RunEntropy.prob
    positivity
  · intro s h
    have he : (univ.filter fun w => f w = s) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact h ((mem_filter.mp hw).2 ▸ hc w)
    simp [RunEntropy.prob, he]

theorem cyclic_add {d : ℕ} (i : Fin (d+1)) (j : ℕ) :
    cyclic i j = i + (j : Fin (d+1)) := by
  ext
  simp [cyclic, Fin.val_add, Nat.add_mod_mod]

def successor (d : ℕ) : ZMod (d+1) ≃ Fin (d+1) where
  toFun i := (show Fin (d+1) from i) + 1
  invFun i := (show Fin (d+1) from i - 1)
  left_inv i := add_sub_cancel_right (show Fin (d+1) from i) 1
  right_inv i := sub_add_cancel i 1

theorem starts_eq {d t : ℕ} (w : Fin (d+1) → Bool) :
    starts w t = ((univ : Finset (ZMod (d+1))).filter (RunEntropy.marked t w)).map (successor d).toEmbedding := by
  classical
  ext i
  rw [starts, mem_filter, mem_map_equiv]
  simp only [mem_univ, true_and, mem_filter]
  rw [show d+1-1=d by omega]
  change (w (cyclic i d) = true ∧ ∀ j < t, w (cyclic i j) = false) ↔
    w (i-1) = true ∧ ∀ a : ℕ, 0 < a → a ≤ t → w ((i-1)+(a : Fin (d+1))) = false
  have last : (d : Fin (d+1)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one (R := Fin (d+1)), ← Nat.cast_add]
    exact Fin.natCast_self _
  simp only [cyclic_add, last, ← sub_eq_add_neg]
  constructor
  · rintro ⟨h, tail⟩
    refine ⟨h, ?_⟩
    rintro (_ | a) ha hat
    · omega
    · simpa [Nat.cast_succ, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using tail a (by omega)
  · rintro ⟨h, tail⟩
    refine ⟨h, fun j hj => ?_⟩
    simpa [Nat.cast_succ, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using tail (j+1) (by omega) (by omega)

end CyclicLocationEntropy

namespace CyclicLocationEntropy
open Real OMA.S_mo_302342

theorem log_room {l : ℕ} (h : 8 ≤ l) : 16*l ≤ 2^l := by
  induction l, h using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

theorem scale {n : ℕ} (h : 256 ≤ n) :
    let t := threshold n
    let k := count n
    0 < k ∧ k ≤ n ∧ 2*(t+1) ≤ n ∧ 8 ≤ (n:ℝ)/2^(t+1) ∧
    (k:ℝ) ≤ (n:ℝ)/2^(t+1)/2 ∧ k*(t+1) ≤ n ∧ 1 ≤ k*(t+1) ∧
    (1/4:ℝ)*k*Real.logb 2 (Real.logb 2 n) ≤ (((k*(t+1):ℕ):ℝ)-1)/2 := by
  intro t k
  let l := Nat.log 2 n
  have hn : n ≠ 0 := by omega
  have hl : 8 ≤ l := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn).mpr h
  have hl0 : l ≠ 0 := by omega
  have hnl : 16*l ≤ n := (log_room hl).trans (Nat.pow_log_le_self 2 hn)
  have hkm : k = n/(8*l) := by
    change n / (8 * max 1 l) = _
    rw [max_eq_right (by omega)]
  have hden : 0 < 8*l := by omega
  have hkk : 2 ≤ k := by rw [hkm, Nat.le_div_iff_mul_le hden]; omega
  have hprod : k*(8*l) ≤ n := by rw [hkm]; exact Nat.div_mul_le_self _ _
  have ht : t+1 ≤ l := Nat.log_lt_self 2 hl0
  have ht2 : 2^(t+1) ≤ 2*l := by
    rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hl0)
  have hkt : k*(t+1) ≤ n := (Nat.mul_le_mul_left k (show t+1 ≤ 8*l by omega)).trans hprod
  have htwo : 2 ≤ k*(t+1) := hkk.trans (Nat.le_mul_of_pos_right k (by omega))
  have hN : 8*2^(t+1) ≤ n := by omega
  have hKN : (k*2)*2^(t+1) ≤ n := by
    calc
      _ ≤ (k*2)*(2*l) := Nat.mul_le_mul_left _ ht2
      _ ≤ k*(8*l) := by nlinarith
      _ ≤ n := hprod
  have hreal : 1 < (2:ℝ) := by norm_num
  have ha : Real.logb 2 n < (l:ℝ)+1 := by
    have z := Nat.lt_floor_add_one (Real.logb 2 n)
    simpa [l, ← Real.natFloor_logb_natCast 2 n] using z
  have hb : l+1 ≤ 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) l
  have hc : Real.logb 2 n ≤ (2:ℝ)^(t+1) := ha.le.trans (by exact_mod_cast hb)
  have hlog : Real.logb 2 (Real.logb 2 n) ≤ (t+1 : ℕ) := by
    have hnR : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have z := (Real.strictMonoOn_logb hreal).monotoneOn
      (show 0 < Real.logb 2 n from Real.logb_pos hreal hnR) (show 0 < (2:ℝ)^(t+1) by positivity) hc
    simpa only [Real.logb_pow,Real.logb_self_eq_one hreal,mul_one] using z
  refine ⟨by omega, (Nat.le_mul_of_pos_right k (by omega : 0 < 8*l)).trans hprod, by omega,
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hN),
    (le_div_iff₀ (by norm_num)).mpr ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hKN)),
    hkt, by omega, ?_⟩
  have z := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
  have two : (2:ℝ) ≤ (k:ℝ)*(t+1:ℕ) := by exact_mod_cast htwo
  push_cast
  push_cast at z two
  linarith

end CyclicLocationEntropy

namespace CyclicLocationEntropy
open Finset Real OMA.S_mo_302342
open scoped BigOperators Classical

theorem count_forced_markers {n t : ℕ} [NeZero n] (ht : t < n) (U : Finset (ZMod n))
    (E : Finset (ZMod n → Bool)) (forced : ∀ w ∈ E, ∀ i ∈ U, RunEntropy.marked t w i) :
    E.card ≤ 2 ^ (n - U.card * (t+1)) := by
  have sub : E ⊆ univ.filter (fun w : ZMod n → Bool => ∀ i ∈ U, RunEntropy.marked t w i) := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, forced w hw⟩
  exact (card_le_card sub).trans (RunEntropy.fixed_markers_count ht U)

theorem large_good {d t k : ℕ} (ht : 2*(t+1) ≤ d+1)
    (hμ : 8 ≤ ((d+1 : ℕ) : ℝ)/2^(t+1)) (hk : (k:ℝ) ≤ ((d+1 : ℕ) : ℝ)/2^(t+1)/2) :
    let G := univ.filter fun w : Fin (d+1) → Bool => k ≤ (starts w t).card
    (2:ℝ)^(d+1)/2 ≤ (G.card:ℝ) := by
  intro G
  let μ : ℝ := ((d+1 : ℕ) : ℝ)/2^(t+1)
  let B := univ.filter fun w : Fin (d+1) → Bool => ¬ k ≤ (starts w t).card
  have sub : B ⊆ univ.filter (fun w : ZMod (d+1) → Bool => RunEntropy.hits t w < μ/2) := by
    intro w hw
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h := (mem_filter.mp hw).2
    rw [starts_eq, card_map] at h
    change RunEntropy.hits (n:=d+1) t w < μ/2
    have eqc := RunEntropy.flag_sum (fun i : ZMod (d+1) => RunEntropy.marked t w i)
    calc
      _ = _ := eqc
      _ < (k:ℝ) := by exact_mod_cast Nat.lt_of_not_ge h
      _ ≤ _ := hk
  have b := RunEntropy.too_few (n:=d+1) ht
  change _ ≤ 4 / μ at b
  have hpos : 0 < μ := by change 8 ≤ μ at hμ; linarith
  have hd : 0 < (2:ℝ)^(d+1) := by positivity
  have hb : (B.card:ℝ) / 2^(d+1) ≤ 1/2 := calc
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) hd.le
    _ ≤ 4 / μ := b
    _ ≤ 1/2 := (div_le_iff₀ hpos).mpr (by change 8 ≤ μ at hμ; linarith)
  have htot : G.card+B.card = 2^(d+1) := by
    dsimp [G,B]
    rw [card_filter_add_card_filter_not, card_univ]
    simp [Fintype.card_pi_const]
  have htR : (G.card:ℝ)+(B.card:ℝ) = 2^(d+1) := by exact_mod_cast htot
  linarith [(div_le_iff₀ hd).mp hb]

theorem selector_bound {d t k : ℕ} (ht : 2*(t+1) ≤ d+1) (hk : k ≤ d+1)
    (hμ : 8 ≤ ((d+1 : ℕ) : ℝ)/2^(t+1)) (hkμ : (k:ℝ) ≤ ((d+1 : ℕ) : ℝ)/2^(t+1)/2)
    (hkn : k*(t+1) ≤ d+1) (hkt : 1 ≤ k*(t+1)) :
    ∃ f : (Fin (d+1) → Bool) → Finset (Fin (d+1)),
      (∀ w, (f w).card = k) ∧ (∀ w, k ≤ (starts w t).card → f w ⊆ starts w t) ∧
      (((k*(t+1):ℕ):ℝ)-1)/2 ≤ entropy f := by
  have pick (w : Fin (d+1) → Bool) : ∃ s : Finset (Fin (d+1)),
      s.card = k ∧ (k ≤ (starts w t).card → s ⊆ starts w t) := by
    by_cases h : k ≤ (starts w t).card
    · obtain ⟨s,hs,hh⟩ := exists_subset_card_eq h
      exact ⟨s,hh,fun _ => hs⟩
    · obtain ⟨s,_,hh⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin (d+1)))) (n:=k) (by simpa using hk)
      exact ⟨s,hh,fun hn => (h hn).elim⟩
  choose f hf hsub using pick
  refine ⟨f,hf,hsub,?_⟩
  let G := univ.filter fun w : Fin (d+1) → Bool => k ≤ (starts w t).card
  have hG : (2:ℝ)^(d+1)/2 ≤ G.card := large_good ht hμ hkμ
  have hp : (0:ℝ) < G.card := lt_of_lt_of_le (by positivity) hG
  have hg : G.Nonempty := card_pos.mp (by exact_mod_cast hp)
  let K := 2^(d+1-k*(t+1))
  have cap (s : Finset (Fin (d+1))) : (G.filter fun w => f w = s).card ≤ K := by
    by_cases hne : (G.filter fun w => f w = s).Nonempty
    · obtain ⟨w,hw⟩ := hne
      have hs : s.card=k := (mem_filter.mp hw).2 ▸ hf w
      let U := s.map (successor d).symm.toEmbedding
      have hU : U.card = k := (card_map _).trans hs
      let E : Finset (Fin (d+1) → Bool) := G.filter fun w => f w = s
      change E.card ≤ 2 ^ (d+1-k*(t+1))
      have bound := count_forced_markers (n:=d+1) (t:=t) (by omega) U E
      rw [hU] at bound
      have forced (w : Fin (d+1) → Bool) (hw : w ∈ E) : ∀ i ∈ U, RunEntropy.marked t w i := by
        obtain ⟨hw,he⟩ := mem_filter.mp hw
        have hh := hsub w (mem_filter.mp hw).2
        rw [he,starts_eq] at hh
        intro i hi
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
        have h := hh hj
        rw [mem_map_equiv] at h
        exact (mem_filter.mp h).2
      exact bound forced
    · simp [not_nonempty_iff_eq_empty.mp hne]
  have low := RunEntropy.uniform_entropy_lower G hg f (K:=K) (by dsimp [K]; positivity) cap
  rw [entropy_eq]
  apply (le_div_iff₀ (Real.log_pos (by norm_num : 1 < (2:ℝ)))).mpr
  apply le_trans _ low
  have hn : (Fintype.card (Fin (d+1) → Bool) : ℝ) = (2:ℝ)^(d+1) := by simp [Fintype.card_pi_const]
  rw [hn]
  have ghalf : 1/2 ≤ (G.card:ℝ)/2^(d+1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hK : (K:ℝ) = (2:ℝ)^(d+1-k*(t+1)) := by simp [K]
  have split : (2:ℝ)^(d+1) = 2^(k*(t+1))*2^(d+1-k*(t+1)) := by rw [← pow_add]; congr 1; omega
  have bound : (2:ℝ)^(k*(t+1)-1) ≤ (G.card:ℝ)/K := by
    rw [hK]
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_trans _ hG
    rw [split]
    have hh : (2:ℝ)^(k*(t+1)) = 2^(k*(t+1)-1)*2 := by
      rw [← pow_succ]; congr 1; omega
    rw [hh]
    linarith
  have lb := Real.log_le_log (by positivity) bound
  rw [Real.log_pow, Nat.cast_sub hkt, Nat.cast_one] at lb
  have lpos : 0 ≤ (((k*(t+1):ℕ):ℝ)-1)*Real.log 2 :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hkt)) (by positivity)
  calc
    _ = 1/2*((((k*(t+1):ℕ):ℝ)-1)*Real.log 2) := by ring
    _ ≤ _ := mul_le_mul ghalf lb lpos (by positivity)

end CyclicLocationEntropy

open Filter OMA.S_mo_302342 CyclicLocationEntropy

theorem OMA.solution : type_of% @OMA.S_mo_302342.main := by
  refine ⟨⟨1/4, by norm_num, ?_⟩, upper⟩
  filter_upwards [eventually_ge_atTop 256] with n hn
  obtain _ | d := n
  · omega
  obtain ⟨hk,hkn,ht,hμ,hkμ,hprod,hpos,hscale⟩ := scale hn
  obtain ⟨f,hcard,hsub,hentropy⟩ := selector_bound ht hkn hμ hkμ hprod hpos
  exact ⟨hk,f,hcard,hsub,hscale.trans hentropy⟩
