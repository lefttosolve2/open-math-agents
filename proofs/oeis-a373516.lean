import OMAStatements.S_oeis_a373516
/- Conjecture: Bryle Morga, OEIS A373516. Statement: MasonEAX1337, PR 59455.
   Proof developed by Hermes (gpt-6.2-astra). -/
namespace A373516Check
abbrev kids : ℕ ≃ Finset ℕ := Finset.equivBitIndices
lemma q18 {x i : ℕ} (h : i ∈ kids x) : i < x := by
  have hi : i ∈ x.bitIndices := by simpa [kids, Finset.equivBitIndices] using h
  exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.two_pow_le_of_mem_bitIndices hi)
noncomputable def q14 (x : ℕ) : ZFSet.{0} := ZFSet.range fun i : kids x => q14 i.val
termination_by x
decreasing_by exact q18 i.property
lemma q10 {x : ℕ} {s : ZFSet.{0}} : s ∈ q14 x ↔ ∃ i ∈ kids x, q14 i = s := by
  rw [q14, ZFSet.mem_range]; simp
lemma q70 : Function.Injective q14 := by
  intro x; induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y eq
    apply kids.injective; ext i; constructor
    · intro hi
      have hmem : q14 i ∈ q14 x := q10.mpr ⟨i,hi,rfl⟩
      rw [eq] at hmem
      obtain ⟨j,hj,e⟩ := q10.mp hmem
      rwa [ih i (q18 hi) e.symm]
    · intro hi
      have hmem : q14 i ∈ q14 y := q10.mpr ⟨i,hi,rfl⟩
      rw [← eq] at hmem
      obtain ⟨j,hj,e⟩ := q10.mp hmem
      rwa [← ih j (q18 hj) e]
def wt (x : ℕ) : ℕ := if x = 0 then 3 else 2 + ∑ i ∈ (kids x).attach, wt i.val
termination_by x
decreasing_by exact q18 i.property

open OMA.S_oeis_a373516
def q0 : Contents → ℕ
  | .empty => kids.symm ∅
  | .cons e r => kids.symm (insert (q0 e) (kids (q0 r)))
lemma q36 (c : Contents) : q14 (q0 c) = value c := by
  induction c with
  | empty =>
    apply ZFSet.ext; intro z
    simp [q10,q0,value]
  | cons e r he hr =>
    apply ZFSet.ext; intro z
    rw [value,ZFSet.mem_insert_iff,← he,← hr,q10,q10]
    simp only [q0, Equiv.apply_symm_apply, Finset.mem_insert] 
    constructor
    · rintro ⟨i,hi,hz⟩
      rcases hi with rfl | hi
      · exact Or.inl hz.symm
      · exact Or.inr ⟨_,hi,hz⟩
    · rintro (h|⟨i,hi,hz⟩)
      · exact ⟨_,Or.inl rfl,h.symm⟩
      · exact ⟨_,Or.inr hi,hz⟩
lemma q63 (n : ℕ) : a n = {i : ℕ | ∃ c, contentsLength c + 2 = n ∧ q0 c = i}.ncard := by
  let A := {i : ℕ | ∃ c, contentsLength c + 2 = n ∧ q0 c = i}
  have h : {s : ZFSet.{0} | ∃ c, contentsLength c + 2 = n ∧ value c = s} = q14 '' A := by
    ext s; constructor
    · rintro ⟨c,hc,rfl⟩; exact ⟨_,⟨c,hc,rfl⟩,q36 c⟩
    · rintro ⟨_,⟨c,hc,rfl⟩,rfl⟩; exact ⟨c,hc,(q36 c).symm⟩
  exact (congrArg Set.ncard h).trans (Set.ncard_image_of_injective _ q70)
end A373516Check

namespace A373516Check
open OMA.S_oeis_a373516
@[simp] lemma q5 : kids 0 = ∅ := by decide
@[simp] lemma q19 : q0 .empty = 0 := kids.injective (by simp [q0])
@[simp] lemma q11 (e r : Contents) : kids (q0 (.cons e r)) = insert (q0 e) (kids (q0 r)) := by simp [q0]
@[simp] lemma q13 (e r : Contents) : q0 (.cons e r) ≠ 0 := by
  intro h; have H := congrArg kids h; rw [q11,q5] at H; exact Finset.insert_ne_empty _ _ H
lemma wt_eq (x : ℕ) : wt x = if x = 0 then 3 else 2 + ∑ i ∈ kids x, wt i := by
  rw [wt]; simp [Finset.sum_attach]
lemma q58 (e : Contents) : wt (q0 (.cons e .empty)) = 2 + wt (q0 e) := by
  rw [wt_eq,if_neg (q13 _ _),q11,q19,q5]; simp
lemma q59 (e f s : Contents) : wt (q0 (.cons e (.cons f s))) =
    wt (q0 (.cons f s)) + if q0 e ∈ kids (q0 (.cons f s)) then 0 else wt (q0 e) := by
  let r := Contents.cons f s
  change wt (q0 (.cons e r)) = wt (q0 r) + _
  rw [wt_eq,wt_eq (q0 r),if_neg (q13 e r),if_neg (q13 f s),q11]
  by_cases h : q0 e ∈ kids (q0 r)
  · rw [Finset.insert_eq_of_mem h,if_pos h]; omega
  · rw [Finset.sum_insert h,if_neg h]; omega

def q6 : Contents → List ℕ
  | .empty => []
  | .cons e r => (if q0 e ∈ kids (q0 r) then [q0 e] else []) ++ q6 e ++ q6 r
lemma q17 (c : Contents) : contentsLength c + 3 = wt (q0 c) + ((q6 c).map wt).sum := by
  induction c with
  | empty => rw [q19,wt_eq]; rfl
  | cons e r he hr =>
    rw [q6,List.map_append,List.map_append,List.sum_append,List.sum_append]
    cases r with
    | empty => rw [q58]; simp [contentsLength,q6] at *; omega
    | cons f s =>
      rw [q59]
      change 2 + contentsLength e + contentsLength (.cons f s) + 1 + 3 = _
      by_cases h : q0 e ∈ kids (q0 (.cons f s)) <;> simp only [h, if_true,if_false,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega
end A373516Check

namespace A373516Check
open OMA.S_oeis_a373516
inductive Below (i : ℕ) : ℕ → Prop
  | direct {x} : i ∈ kids x → Below i x
  | via {j x} : j ∈ kids x → Below i j → Below i x
lemma Below.monoKids {i x y} (h : Below i x) (hs : kids x ⊆ kids y) : Below i y := by
  cases h with
  | direct h => exact .direct (hs h)
  | via h hi => exact .via (hs h) hi
lemma q51 {i : ℕ} (c : Contents) (h : i ∈ q6 c) : Below i (q0 c) := by
  induction c with
  | empty => simp [q6] at h
  | cons e r he hr =>
    have hm : q0 e ∈ kids (q0 (.cons e r)) := by rw [q11]; exact Finset.mem_insert_self _ _
    have hs : kids (q0 r) ⊆ kids (q0 (.cons e r)) := by rw [q11]; exact Finset.subset_insert _ _
    simp only [q6,List.mem_append] at h
    rcases h with (h|h)|h
    · split at h
      · simp only [List.mem_singleton] at h; exact h ▸ Below.direct hm
      · simp at h
    · exact .via hm (he h)
    · exact (hr h).monoKids hs
lemma q48 (x : ℕ) : ∃ c : Contents, q0 c = x ∧ q6 c = [] := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    suffices H : ∀ s : Finset ℕ, s ⊆ kids x → ∃ c : Contents, kids (q0 c) = s ∧ q6 c = [] by
      obtain ⟨c,hc,hd⟩ := H _ (by rfl); exact ⟨c,kids.injective hc,hd⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨.empty,by rw [q19,q5],rfl⟩
    | @insert i s hi hs =>
      intro sub
      obtain ⟨e,he,de⟩ := ih i (q18 (sub (Finset.mem_insert_self _ _)))
      obtain ⟨r,hr,dr⟩ := hs ((Finset.subset_insert _ _).trans sub)
      exact ⟨.cons e r,by rw [q11,he,hr],by simp only [q6,he,hr,hi,if_false,de,dr,List.append_nil]⟩
lemma q31 (x : ℕ) : ∃ c, q0 c = x ∧ contentsLength c + 3 = wt x := by
  obtain ⟨c,h,d⟩ := q48 x
  exact ⟨c,h,by simpa [d,h] using q17 c⟩
end A373516Check

namespace A373516Check
open OMA.S_oeis_a373516
def q27 : Contents → ℕ
  | .empty => 0
  | .cons _ _ => 1
lemma q96 {r s : Contents} (h : q0 r = q0 s) :
    q27 r = q27 s := by
  cases r <;> cases s <;> try rfl
  · exact False.elim (q13 _ _ (h.symm.trans q19))
  · exact False.elim (q13 _ _ (h.trans q19))
lemma q84 (c : Contents) (i : ℕ) (hi : Below i (q0 c)) :
    ∃ d, q0 d = q0 c ∧ contentsLength d = contentsLength c + wt i := by
  induction c with
  | empty => cases hi <;> simp_all only [q19,q5,Finset.notMem_empty]
  | cons e r he hr =>
    cases hi with
    | direct h =>
      obtain ⟨b,hb,lb⟩ := q31 i
      refine ⟨.cons b (.cons e r),kids.injective ?_,?_⟩
      · rw [q11,hb,Finset.insert_eq_of_mem h]
      · change 2 + contentsLength b + contentsLength (.cons e r) + 1 = _; omega
    | @via j _ hj hij =>
      rw [q11,Finset.mem_insert] at hj
      rcases hj with rfl|hj
      · obtain ⟨d,hd,ld⟩ := he hij
        exact ⟨.cons d r,by simp only [q0,hd],by simp only [contentsLength,ld]; omega⟩
      · obtain ⟨d,hd,ld⟩ := hr (.via hj hij)
        exact ⟨.cons e d,by simp only [q0,hd],by change 2 + contentsLength e + contentsLength d + q27 d = 2 + contentsLength e + contentsLength r + q27 r + wt i; rw [ld,q96 hd]; omega⟩
lemma q85 (x : ℕ) (L : List ℕ) (h : ∀ i ∈ L, Below i x) :
    ∃ c, q0 c = x ∧ contentsLength c + 3 = wt x + (L.map wt).sum := by
  induction L with
  | nil => simpa using q31 x
  | cons i L ih =>
    obtain ⟨c,hc,lc⟩ := ih fun j hj => h _ (List.mem_cons_of_mem _ hj)
    obtain ⟨d,hd,ld⟩ := q84 c i (hc ▸ h i List.mem_cons_self)
    exact ⟨d,hd.trans hc,by simp only [ld,List.map_cons,List.sum_cons]; omega⟩
lemma q20 (x n : ℕ) : (∃ c, q0 c = x ∧ contentsLength c + 3 = n) ↔
    ∃ L : List ℕ, (∀ i ∈ L, Below i x) ∧ wt x + (L.map wt).sum = n := by
  constructor
  · rintro ⟨c,rfl,h⟩; exact ⟨q6 c,fun _ hi => q51 c hi,(q17 c).symm.trans h⟩
  · rintro ⟨L,h,rfl⟩; exact q85 x L h
end A373516Check

namespace A373516Check
lemma q28 {x i : ℕ} (hi : i ∈ kids x) : wt i < wt x := by
  have hx : x ≠ 0 := by rintro rfl; rw [q5] at hi; exact Finset.notMem_empty i hi
  have H := Finset.single_le_sum (s := kids x) (f := wt) (fun _ _ => Nat.zero_le _) hi
  rw [wt_eq x,if_neg hx]; omega
lemma q24 (n : ℕ) : {x | wt x < n}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    classical
    let T := ih.toFinset.powerset.image kids.symm
    apply T.finite_toSet.subset
    intro x hx
    refine Finset.mem_image.mpr ⟨kids x,Finset.mem_powerset.mpr ?_,kids.symm_apply_apply x⟩
    intro i hi; apply ih.mem_toFinset.mpr
    change wt i < n; change wt x < n+1 at hx; have := q28 hi; omega
noncomputable def pool (n : ℕ) : Finset ℕ := (q24 n).toFinset
@[simp] lemma mem_pool {i n} : i ∈ pool n ↔ wt i < n := Set.Finite.mem_toFinset _
lemma finite_attainable (n : ℕ) : {i : ℕ | ∃ c, OMA.S_oeis_a373516.contentsLength c + 2 = n ∧ q0 c = i}.Finite := by
  apply (q24 (n+2)).subset
  rintro _ ⟨c,hn,rfl⟩; change wt (q0 c) < n+2; have := q17 c; omega
end A373516Check

namespace A373516Check
section
variable {α : Type*} [DecidableEq α]
def q8 (w : α → ℕ) (B : ℕ) (s : Finset α) := ∏ i ∈ s, (1 + B^(w i))
lemma q71 (w : α → ℕ) (B : ℕ) (s : Finset α) :
    q8 w B s = ∑ t ∈ s.powerset, B^(∑ i ∈ t, w i) := by
  simp only [q8,Finset.prod_one_add,Finset.prod_pow_eq_pow_sum]
lemma q64 (w : α → ℕ) (B : ℕ) (s : Finset α) (hB : s.card < B) (v : ℕ) :
    (∑ i ∈ s, B^(w i)) / B^v % B = (s.filter fun i => w i = v).card := by
  have pos : 0 < B := by omega
  let L := s.filter fun i => w i < v
  let M := s.filter fun i => w i = v
  let U := s.filter fun i => v < w i
  have splitSum : (∑ i ∈ s, B^w i) = (∑ i ∈ L, B^w i) + M.card * B^v + ∑ i ∈ U, B^w i := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => w i < v)]
    rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun i => ¬ w i < v) (fun i => w i = v)]
    have e1 : ((s.filter fun i => ¬ w i < v).filter fun i => w i = v) = M := by ext; simp [M]; omega
    have e2 : ((s.filter fun i => ¬ w i < v).filter fun i => ¬ w i = v) = U := by ext i; simp only [U,Finset.mem_filter]; grind
    rw [e1,e2,add_assoc]; congr 2
    calc
      _ = ∑ _i ∈ M, B^v := Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by simp
  have low : (∑ i ∈ L, B^w i) < B^v := by
    cases v with
    | zero => simp [L]
    | succ v =>
      calc
        _ ≤ ∑ _i ∈ L, B^v := Finset.sum_le_sum fun i hi => Nat.pow_le_pow_right pos (by have := (Finset.mem_filter.mp hi).2; omega)
        _ = L.card * B^v := by simp
        _ < B^(v+1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (Finset.card_filter_le _ _) hB) (pow_pos pos _)
  have high : B^(v+1) ∣ ∑ i ∈ U, B^w i := by
    apply Finset.dvd_sum; intro i hi; exact pow_dvd_pow B (Finset.mem_filter.mp hi).2
  obtain ⟨t,ht⟩ := high
  rw [splitSum,ht,pow_succ, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos pos _),Nat.add_mul_div_right _ _ (pow_pos pos _),Nat.div_eq_of_lt low,zero_add,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Finset.card_filter_le _ _) hB)
end
end A373516Check

namespace A373516Check
noncomputable section
open Classical
def q9 (u : Bool) (x : ℕ) := u = false ∨ (x ≠ 2 ∧ ¬ Below 2 x)
def q1 (u : Bool) (k : ℕ) : Finset ℕ := (pool k).filter (q9 u)
lemma wt0 : wt 0 = 3 := by rw [wt_eq,if_pos rfl]
lemma kids1 : kids 1 = {0} := by decide
lemma kids2 : kids 2 = {1} := by decide
lemma wt1 : wt 1 = 5 := by rw [wt_eq,if_neg (by decide),kids1]; simp [wt0]
lemma wt2 : wt 2 = 7 := by rw [wt_eq,if_neg (by decide),kids2]; simp [wt1]
lemma q65 (x : ℕ) : 0 < wt x := by rw [wt_eq]; split <;> omega
lemma q66 (x : ℕ) : 3 ≤ wt x := by
  by_cases hx : x = 0
  · simp [hx,wt0]
  have hn : (kids x).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; exact fun h => hx (kids.injective (h.trans q5.symm))
  obtain ⟨i,hi⟩ := hn; have := q28 hi
  rw [wt_eq x,if_neg hx]; have := Finset.single_le_sum (s:=kids x) (f:=wt) (fun _ _ => Nat.zero_le _) hi; have := q65 i; omega
lemma q15 {u x} (hx : x ≠ 2) : q9 u x ↔ ∀ i ∈ kids x, q9 u i := by
  cases u
  · simp [q9]
  change (true = false ∨ (x ≠ 2 ∧ ¬ Below 2 x)) ↔ _
  simp only [q9,Bool.true_eq_false,false_or, ne_eq] at *
  rw [and_iff_right hx]
  constructor
  · intro h i hi; exact ⟨fun eq => h (eq ▸ Below.direct hi), fun hb => h (.via hi hb)⟩
  · intro h hb; cases hb with
    | direct hi => exact (h _ hi).1 rfl
    | via hi hb => exact (h _ hi).2 hb

def forms (s : Finset ℕ) (v : ℕ) := (s.powerset.filter (fun t => ∑ i ∈ t, wt i = v)).image kids.symm
lemma q16 {s v x} : x ∈ forms s v ↔ kids x ⊆ s ∧ ∑ i ∈ kids x, wt i = v := by
  simp only [forms,Finset.mem_image,Finset.mem_filter,Finset.mem_powerset]; constructor
  · rintro ⟨t,⟨hs,hv⟩,rfl⟩; simpa only [Equiv.apply_symm_apply] using And.intro hs hv
  · rintro h; exact ⟨kids x,h,kids.symm_apply_apply _⟩
lemma q44 (s : Finset ℕ) (v B : ℕ) (hb : 2^s.card < B) :
    (forms s v).card = q8 wt B s / B^v % B := by
  rw [q71,q64 _ _ _ (by simpa using hb),forms,Finset.card_image_of_injective _ kids.symm.injective]
lemma q2 {u k x} : x ∈ q1 u k ↔ wt x < k ∧ q9 u x := by simp [q1]
lemma q67 (u : Bool) (k : ℕ) (hk : 3 < k) (h7 : k ≠ 7) :
    q1 u (k+1) = q1 u k ∪ forms (q1 u k) (k-2) := by
  ext x; rw [q2,Finset.mem_union,q2,q16]; constructor
  · rintro ⟨hw,he⟩; by_cases h : wt x < k
    · exact Or.inl ⟨h,he⟩
    right; have h0 : x ≠ 0 := by rintro rfl; rw [wt0] at h; omega
    have h2 : x ≠ 2 := by rintro rfl; rw [wt2] at h hw; omega
    exact ⟨fun i hi => q2.mpr ⟨by have := q28 hi; omega,(q15 h2).mp he i hi⟩,by rw [wt_eq x,if_neg h0] at h hw; omega⟩
  · rintro (⟨h,e⟩|⟨hs,hv⟩)
    · exact ⟨by omega,e⟩
    have h0 : x ≠ 0 := by rintro rfl; rw [q5,Finset.sum_empty] at hv; omega
    have hw : wt x = k := by rw [wt_eq,if_neg h0,hv]; omega
    have h2 : x ≠ 2 := by rintro rfl; rw [wt2] at hw; omega
    exact ⟨by omega,(q15 h2).mpr fun i hi => (q2.mp (hs hi)).2⟩
end
end A373516Check

namespace A373516Check
noncomputable section
open Classical
lemma q25 {s k x} (hk : 3 < k) (hx : x ∈ forms s (k-2)) : wt x = k := by
  obtain ⟨_,hv⟩ := q16.mp hx
  have h0 : x ≠ 0 := by rintro rfl; rw [q5,Finset.sum_empty] at hv; omega
  rw [wt_eq,if_neg h0,hv]; omega
lemma q49 (u : Bool) (k B : ℕ) (hk : 3 < k) (h7 : k ≠ 7) (hb : 2^(q1 u k).card < B) :
    let d := q8 wt B (q1 u k) / B^(k-2) % B
    (q1 u (k+1)).card = (q1 u k).card + d ∧
      q8 wt B (q1 u (k+1)) = q8 wt B (q1 u k) * (1+B^k)^d := by
  dsimp only
  rw [← q44 _ _ B hb,q67 _ _ hk h7]
  have hd : Disjoint (q1 u k) (forms (q1 u k) (k-2)) := by
    rw [Finset.disjoint_left]; intro x hx hf
    exact (Nat.ne_of_lt (q2.mp hx).1) (q25 hk hf)
  refine ⟨Finset.card_union_of_disjoint hd,?_⟩
  rw [q8,Finset.prod_union hd]; congr 1
  calc
    _ = ∏ _i ∈ forms (q1 u k) (k-2), (1+B^k) := Finset.prod_congr rfl fun i hi => by rw [q25 hk hi]
    _ = _ := by simp
end
end A373516Check

namespace A373516Check
noncomputable section
open Classical
lemma q72 {x} (hx : x ≠ 0) : 5 ≤ wt x := by
  have hn : (kids x).Nonempty := by rw [Finset.nonempty_iff_ne_empty]; exact fun h => hx (kids.injective (h.trans q5.symm))
  obtain ⟨i,hi⟩ := hn
  have h := Finset.single_le_sum (s:=kids x) (f:=wt) (fun _ _ => Nat.zero_le _) hi
  have := q66 i; rw [wt_eq,if_neg hx]; omega
lemma q32 {i x} (hi : i ∈ kids x) : wt i + 2 ≤ wt x := by
  have h0 : x ≠ 0 := by rintro rfl; rw [q5] at hi; exact Finset.notMem_empty i hi
  have := Finset.single_le_sum (s:=kids x) (f:=wt) (fun _ _ => Nat.zero_le _) hi
  rw [wt_eq x,if_neg h0]; omega
lemma q97 {x} (hw : wt x < 7) : x = 0 ∨ x = 1 := by
  have hs : kids x ⊆ {0} := by
    intro i hi; rw [Finset.mem_singleton]; by_contra h; have := q72 h; have := q32 hi; omega
  have H : kids x ∈ ({0} : Finset ℕ).powerset := Finset.mem_powerset.mpr hs
  have he : ({0} : Finset ℕ).powerset = {kids 0,kids 1} := by decide
  simpa only [he,Finset.mem_insert,Finset.mem_singleton,Equiv.apply_eq_iff_eq] using H
lemma q73 {x} (hw : wt x ≤ 8) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have hs : kids x ⊆ {0,1} := by
    intro i hi; rw [Finset.mem_insert,Finset.mem_singleton]; apply q97; have := q32 hi; omega
  have H : kids x ∈ ({0,1} : Finset ℕ).powerset := Finset.mem_powerset.mpr hs
  have he : ({0,1} : Finset ℕ).powerset = {kids 0,kids 1,kids 2,kids 3} := by decide
  simp only [he,Finset.mem_insert,Finset.mem_singleton,Equiv.apply_eq_iff_eq] at H
  rcases H with h|h|h|rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · have k3 : kids 3 = {0,1} := by decide
    rw [wt_eq,if_neg (by decide),k3] at hw; simp [wt0,wt1] at hw
lemma q33 {i x} (h : Below i x) : i < x := by
  induction h with
  | direct h => exact q18 h
  | via h _ ih => exact ih.trans (q18 h)
lemma q46 (u : Bool) : q1 u 8 = if u then {0,1} else {0,1,2} := by
  ext x; rw [q2]; constructor
  · rintro ⟨hw,he⟩; rcases q73 (by omega : wt x ≤ 8) with rfl|rfl|rfl <;> cases u <;> simp_all [q9]
  · cases u <;> simp only [Bool.false_eq_true,if_false,if_true,Finset.mem_insert,Finset.mem_singleton,q9,false_or,true_or]
    · rintro (rfl|rfl|rfl) <;> simp [wt0,wt1,wt2]
    · rintro (rfl|rfl) <;> simp [wt0,wt1] <;> intro h <;> have := q33 h <;> omega
end
end A373516Check

namespace A373516Check
noncomputable section
open Classical
def B : ℕ := 2^640
def start (u : Bool) : ℕ × ℕ :=
  if u then (2,(1+B^5)*(1+B^3)) else (3,(1+B^7)*(1+B^5)*(1+B^3))
def q7 (u : Bool) : ℕ → ℕ × ℕ
  | 0 => start u
  | n+1 => let (c,p) := q7 u n
           let d := p / B^(n+6) % B
           (c+d,p*(1+B^(n+8))^d)
lemma q86 (u : Bool) : ((q1 u 8).card,q8 wt B (q1 u 8)) = start u := by
  cases u <;> rw [q46] <;> simp [start,q8,wt0,wt1,wt2, Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
lemma q87 (u : Bool) (n : ℕ) (hb : ∀ j < n, (q7 u j).1 < 640) :
    ((q1 u (n+8)).card,q8 wt B (q1 u (n+8))) = q7 u n := by
  induction n with
  | zero => exact q86 _
  | succ n ih =>
    have prior := ih fun j hj => hb j (by omega)
    have hc := congrArg Prod.fst prior
    have hp := congrArg Prod.snd prior
    simp only [Prod.fst,Prod.snd] at hc hp
    have hb' : 2^(q1 u (n+8)).card < B := by rw [hc]; exact Nat.pow_lt_pow_right (by decide) (hb n (by omega))
    have H := q49 u (n+8) B (by omega) (by omega) hb'
    dsimp only at H; rw [hp,hc] at H
    have e : n+8-2 = n+6 := by omega
    rw [e] at H
    rw [q7]; apply Prod.ext <;> simp only [Prod.fst,Prod.snd] <;> first | exact H.1 | exact H.2
end
end A373516Check

namespace A373516Check
lemma q45 (u) : Monotone (fun n => (q7 u n).1) := by
  apply monotone_nat_of_le_succ; intro n; simp only [q7]; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q30 : (q7 false 19).1 = 463 ∧ (q7 false 20).1 = 636 ∧ (q7 true 20).1 < 640 := by decide +kernel
lemma q74 (u : Bool) : (q7 u 20).1 < 640 := by cases u <;> have := q30 <;> omega
lemma q40 (u n) (hn : n ≤ 20) : ((q1 u (n+8)).card,q8 wt B (q1 u (n+8))) = q7 u n :=
  q87 u n fun j hj => lt_of_le_of_lt (q45 u (by omega : j ≤ 20)) (q74 u)
end A373516Check

namespace A373516Check
def dig (a k : ℕ) := a / B^k % B
lemma q52 (a l k : ℕ) : dig (a / B^l) k = dig a (l+k) := by simp [dig,Nat.div_div_eq_div_mul,pow_add]
lemma q89 (a l k : ℕ) (hk : k < l) : dig (a % B^l) k = dig a k := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (by omega : k+1 ≤ l)
  rw [ht,show k+1+t = k+(1+t) by omega,pow_add]; simp only [dig,Nat.mod_mul_right_div_self]
  rw [pow_add,pow_one,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

def q21 (a b c d : ℕ) := a ≤ b ∧ a-c ≤ b-d
instance (a b c d : ℕ) : Decidable (q21 a b c d) := inferInstanceAs (Decidable (_ ∧ _))
def q22 : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,a,b,c,d => decide (a < B ∧ b < B ∧ c < B ∧ d < B ∧ q21 a b c d)
  | h+1,a,b,c,d =>
      let p := B^(2^h)
      q22 h (a%p) (b%p) (c%p) (d%p) && q22 h (a/p) (b/p) (c/p) (d/p)
lemma q56 (h a b c d k : ℕ) (ht : q22 h a b c d = true) : q21 (dig a k) (dig b k) (dig c k) (dig d k) := by
  induction h generalizing a b c d k with
  | zero =>
    obtain ⟨ha,hb,hc,hd,H⟩ := of_decide_eq_true ht
    cases k with
    | zero => simpa [dig,Nat.mod_eq_of_lt,ha,hb,hc,hd] using H
    | succ k =>
      have hB : B ≤ B^(k+1) := by exact le_self_pow₀ (Nat.one_le_two_pow : 1 ≤ 2^640) (by omega)
      simp [dig,Nat.div_eq_of_lt (ha.trans_le hB),Nat.div_eq_of_lt (hb.trans_le hB),Nat.div_eq_of_lt (hc.trans_le hB),Nat.div_eq_of_lt (hd.trans_le hB),q21]
  | succ h ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
    by_cases hk : k < 2^h
    · simpa only [q89 _ _ _ hk] using ih _ _ _ _ k hl
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2^h ≤ k)
      simpa only [q52] using ih _ _ _ _ j hr
end A373516Check

namespace A373516Check
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma q82 : q22 14 ((q7 false 19).2 / B^25) ((q7 false 20).2 / B^26)
    ((q7 true 19).2 / B^25) ((q7 true 20).2 / B^26) = true := by decide +kernel
lemma q34 (u n v) (hn : n ≤ 20) : (forms (q1 u (n+8)) v).card = dig (q7 u n).2 v := by
  have H := q40 u n hn
  have hc : (q1 u (n+8)).card = (q7 u n).1 := congrArg Prod.fst H
  have hp : q8 wt B (q1 u (n+8)) = (q7 u n).2 := congrArg Prod.snd H
  rw [q44 _ _ B,hp]; rfl
  rw [hc]; exact Nat.pow_lt_pow_right (by decide) ((q45 u hn).trans_lt (q74 u))
lemma q60 (j : ℕ) : q21 ((forms (q1 false 27) (25+j)).card) ((forms (q1 false 28) (26+j)).card)
    ((forms (q1 true 27) (25+j)).card) ((forms (q1 true 28) (26+j)).card) := by
  rw [q34 false 19 _ (by decide),q34 false 20 _ (by decide),q34 true 19 _ (by decide),q34 true 20 _ (by decide)]
  simpa only [q52] using q56 _ _ _ _ _ j q82
end A373516Check

namespace A373516Check
noncomputable section
open Classical
lemma q68 {s t a b : Finset ℕ} (ha : a ⊆ s) (hb : b ⊆ t) (h : s.card ≤ t.card) (hm : a.card ≤ b.card) :
    ∃ f : ℕ → ℕ, Set.InjOn f s ∧ (∀ x ∈ s, f x ∈ t) ∧ ∀ x ∈ a, f x ∈ b := by
  obtain ⟨r,hr,cr⟩ := Finset.exists_subset_card_eq hm
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α:=a) (β:=r) (by simpa using cr.ge)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α:=↥(s \ a)) (β:=↥(t \ r)) (by simp only [Fintype.card_coe,Finset.card_sdiff_of_subset ha,Finset.card_sdiff_of_subset (hr.trans hb),cr]; omega)
  let f (x : ℕ) := if h : x ∈ a then (g ⟨x,h⟩).val else if z : x ∈ s \ a then (j ⟨x,z⟩).val else 0
  have f1 {x} (h : x ∈ a) : f x = (g ⟨x,h⟩).val := dif_pos h
  have f2 {x} (h : x ∈ s \ a) : f x = (j ⟨x,h⟩).val := by simp only [f,dif_neg (Finset.mem_sdiff.mp h).2,dif_pos h]
  have label {x} (hx : x ∈ s) : f x ∈ r ↔ x ∈ a := by
    by_cases aa : x ∈ a
    · rw [f1 aa]; exact iff_of_true (g ⟨x,aa⟩).property aa
    · have hs := Finset.mem_sdiff.mpr ⟨hx,aa⟩; rw [f2 hs]; exact iff_of_false (Finset.mem_sdiff.mp (j ⟨x,hs⟩).property).2 aa
  refine ⟨f,?_,?_,fun x hx => hr ((label (ha hx)).mpr hx)⟩
  · intro x hx y hy eq; have H : x ∈ a ↔ y ∈ a := (label hx).symm.trans (eq ▸ label hy)
    by_cases xa : x ∈ a
    · rw [f1 xa,f1 (H.mp xa)] at eq; exact congrArg Subtype.val (g.injective (Subtype.ext eq))
    · have xs := Finset.mem_sdiff.mpr ⟨hx,xa⟩; have ys := Finset.mem_sdiff.mpr ⟨hy,fun z => xa (H.mpr z)⟩
      rw [f2 xs,f2 ys] at eq; exact congrArg Subtype.val (j.injective (Subtype.ext eq))
  · intro x hx; by_cases h : x ∈ a
    · exact hb (hr ((label hx).mpr h))
    · have hs := Finset.mem_sdiff.mpr ⟨hx,h⟩; rw [f2 hs]; exact (Finset.mem_sdiff.mp (j ⟨x,hs⟩).property).1
end
end A373516Check

namespace A373516Check
noncomputable section
open Classical
def base (w : ℕ) := forms (q1 false 27) (w-2)
def dest (w : ℕ) := forms (q1 false 28) (w-1)
lemma q29 (k v : ℕ) (hv : 7 ≤ v) : forms (q1 true k) v = (forms (q1 false k) v).filter (fun x => ¬ Below 2 x) := by
  ext x; rw [Finset.mem_filter,q16,q16]
  have h2 (h : ∑ i ∈ kids x, wt i = v) : x ≠ 2 := by rintro rfl; rw [kids2,Finset.sum_singleton,wt1] at h; omega
  constructor
  · rintro ⟨hs,hv'⟩; have E := (q15 (u:=true) (h2 hv')).mpr fun i hi => (q2.mp (hs hi)).2
    exact ⟨⟨fun i hi => q2.mpr ⟨(q2.mp (hs hi)).1,Or.inl rfl⟩,hv'⟩,(E.resolve_left (by decide)).2⟩
  · rintro ⟨⟨hs,hv'⟩,he⟩; exact ⟨fun i hi => q2.mpr ⟨(q2.mp (hs hi)).1,(q15 (h2 hv')).mp (Or.inr ⟨h2 hv',he⟩) i hi⟩,hv'⟩
lemma q53 (w) (hw : 27 ≤ w) : ∃ f : ℕ → ℕ, Set.InjOn f (base w) ∧ (∀ x ∈ base w, f x ∈ dest w) ∧ ∀ x ∈ base w, Below 2 x → Below 2 (f x) := by
  let a := (base w).filter (Below 2)
  let b := (dest w).filter (Below 2)
  have H := q60 (w-27)
  rw [show 25+(w-27) = w-2 by omega,show 26+(w-27) = w-1 by omega,q29 _ _ (by omega),q29 _ _ (by omega)] at H
  change q21 (base w).card (dest w).card ((base w).filter _).card ((dest w).filter _).card at H
  have eq1 := Finset.card_filter_add_card_filter_not (s:=base w) (Below 2)
  have eq2 := Finset.card_filter_add_card_filter_not (s:=dest w) (Below 2)
  have hm : a.card ≤ b.card := by have := H.2; dsimp [a,b]; omega
  obtain ⟨f,inj,mem,mark⟩ := q68 (Finset.filter_subset _ _) (Finset.filter_subset _ _) H.1 hm
  exact ⟨f,inj,mem,fun x hx h => (Finset.mem_filter.mp (mark x (Finset.mem_filter.mpr ⟨hx,h⟩))).2⟩
end
end A373516Check

namespace A373516Check
noncomputable section
open Classical
def pick (x : ℕ) := if h : (kids x).Nonempty then (Finset.exists_max_image (kids x) wt h).choose else 0
lemma q83 {x} (hx : x ≠ 0) : pick x ∈ kids x ∧ ∀ i ∈ kids x, wt i ≤ wt (pick x) := by
  have hn : (kids x).Nonempty := by rw [Finset.nonempty_iff_ne_empty]; exact fun h => hx (kids.injective (h.trans q5.symm))
  simpa only [pick,dif_pos hn] using (Finset.exists_max_image (kids x) wt hn).choose_spec

def q4 (x a b : ℕ) := kids.symm (insert b ((kids x).erase a))
lemma q75 {x a b} (ha : a ∈ kids x) (hm : ∀ i ∈ kids x, wt i ≤ wt a) (hb : wt b = wt a+1) : wt (q4 x a b) = wt x + 1 := by
  have hx : x ≠ 0 := by rintro rfl; simpa only [q5, Finset.notMem_empty] using ha
  have hy : q4 x a b ≠ 0 := by
    intro h; have H := congrArg kids h; rw [q4,Equiv.apply_symm_apply,q5] at H; exact Finset.insert_ne_empty _ _ H
  have hn : b ∉ (kids x).erase a := by intro hi; have := hm b (Finset.mem_of_mem_erase hi); omega
  have H := Finset.add_sum_erase (kids x) wt ha
  rw [wt_eq (q4 ..),if_neg hy,q4,Equiv.apply_symm_apply,Finset.sum_insert hn,wt_eq x,if_neg hx]; omega
lemma q61 {x a b} (ha : a ≠ 2) (hm : Below 2 a → Below 2 b) (h : Below 2 x) : Below 2 (q4 x a b) := by
  have top : b ∈ kids (q4 x a b) := by rw [q4,Equiv.apply_symm_apply]; exact Finset.mem_insert_self _ _
  have side {i} (hi : i ∈ kids x) (hn : i ≠ a) : i ∈ kids (q4 x a b) := by rw [q4,Equiv.apply_symm_apply]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn,hi⟩)
  cases h with
  | direct hi => exact .direct (side hi ha.symm)
  | @via j _ hj h =>
    by_cases e : j = a
    · subst j; exact .via top (hm h)
    · exact .via (side hj e) h
end
end A373516Check
namespace A373516Check
section
variable {α : Type*} [DecidableEq α] (w : α → ℕ)
/-- Uniqueness of the grown child, together with the unaffected remainder. -/
theorem q90 {s t : Finset α} {a b : α}
    (hs : ∀ i ∈ s, w i < w a) (ht : ∀ i ∈ t, w i < w b)
    (h : insert a s = insert b t) : a = b ∧ s = t := by
  have ha : a = b ∨ a ∈ t := Finset.mem_insert.mp (h ▸ Finset.mem_insert_self a s)
  have hb : b = a ∨ b ∈ s := Finset.mem_insert.mp (h.symm ▸ Finset.mem_insert_self b t)
  have hab : a = b := by
    rcases ha with ha|ha
    · exact ha
    rcases hb with hb|hb
    · exact hb.symm
    exact (lt_asymm (ht a ha) (hs b hb)).elim
  subst b
  have h1 : a ∉ s := fun z => (Nat.lt_irrefl _) (hs a z)
  have h2 : a ∉ t := fun z => (Nat.lt_irrefl _) (ht a z)
  exact ⟨rfl, by simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun u : Finset α => u.erase a) h⟩
end
end A373516Check
namespace A373516Check
noncomputable section
open Classical
def Stage (w : ℕ) (f : ℕ → ℕ) := Set.InjOn f {x | wt x = w} ∧ ∀ x, wt x = w → wt (f x) = w+1 ∧ (Below 2 x → Below 2 (f x))
lemma q76 (w : ℕ) (hw : 27 ≤ w) : ∃ f, Stage w f := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    choose G hG using fun j (hj : j < w) (hj' : 27 ≤ j) => ih j hj hj'
    let g (x : ℕ) := if h : wt x < w ∧ 27 ≤ wt x then G (wt x) h.1 h.2 x else 0
    have gs {x} (h : wt x < w ∧ 27 ≤ wt x) : wt (g x) = wt x + 1 ∧ (Below 2 x → Below 2 (g x)) := by
      rw [show g x = _ from dif_pos h]; exact (hG _ h.1 h.2).2 _ rfl
    have gi {x y} (hx : wt x < w ∧ 27 ≤ wt x) (hy : wt y < w ∧ 27 ≤ wt y) (eq : g x = g y) : x = y := by
      have H := congrArg wt eq; rw [(gs hx).1,(gs hy).1] at H; have e : wt x = wt y := by omega
      simp only [g,dif_pos hx,dif_pos hy] at eq
      exact (hG (wt x) hx.1 hx.2).1 rfl e.symm (by convert! eq using 2)
    obtain ⟨f,fi,ft,fm⟩ := q53 w hw
    let grow (x : ℕ) := q4 x (pick x) (g (pick x))
    let useBig (x : ℕ) := 27 ≤ wt (pick x)
    have ps {x} (hx : wt x = w) := q83 (x:=x) (by rintro rfl; rw [wt0] at hx; omega)
    have adm {x} (hx : wt x = w) (h : useBig x) : wt (pick x) < w ∧ 27 ≤ wt (pick x) := ⟨hx ▸ q28 (ps hx).1,h⟩
    have small {x} (hx : wt x = w) (h : ¬ useBig x) : x ∈ base w := by
      apply q16.mpr; constructor
      · intro i hi; exact q2.mpr ⟨lt_of_le_of_lt ((ps hx).2 i hi) (Nat.lt_of_not_ge h),Or.inl rfl⟩
      · have h0 : x ≠ 0 := by rintro rfl; rw [wt0] at hx; omega
        rw [wt_eq x,if_neg h0] at hx; omega
    have out {x} (hx : wt x = w) (h : useBig x) : grow x ∉ dest w := by
      intro hd
      have hi : g (pick x) ∈ kids (grow x) := by simp only [grow,q4,Equiv.apply_symm_apply]; exact Finset.mem_insert_self _ _
      have := (q2.mp ((q16.mp hd).1 hi)).1
      have := (gs (adm hx h)).1; dsimp [useBig] at h; omega
    refine ⟨fun x => if useBig x then grow x else f x,?_,?_⟩
    · intro x hx y hy eq
      change wt x = w at hx; change wt y = w at hy
      by_cases h : useBig x <;> by_cases k : useBig y <;> simp only [h,k,if_true,if_false] at eq
      · have maxlt {z} (hz : wt z = w) (h : useBig z) : ∀ i ∈ (kids z).erase (pick z), wt i < wt (g (pick z)) := by
          intro i hi; have := (ps hz).2 i (Finset.mem_of_mem_erase hi); rw [(gs (adm hz h)).1]; omega
        have E := congrArg kids eq; simp only [grow,q4,Equiv.apply_symm_apply] at E
        obtain ⟨e,s⟩ := q90 wt (maxlt hx h) (maxlt hy k) E
        have A := gi (adm hx h) (adm hy k) e
        apply kids.injective; calc
          kids x = insert (pick x) ((kids x).erase (pick x)) := (Finset.insert_erase (ps hx).1).symm
          _ = insert (pick y) ((kids y).erase (pick y)) := by rw [s,A]
          _ = kids y := Finset.insert_erase (ps hy).1
      · exact False.elim (out hx h (eq ▸ ft y (small hy k)))
      · exact False.elim (out hy k (eq ▸ ft x (small hx h)))
      · exact fi (small hx h) (small hy k) eq
    · intro x hx; by_cases h : useBig x
      · simp only [if_pos h]; have hs := gs (adm hx h)
        exact ⟨(q75 (ps hx).1 (ps hx).2 hs.1).trans (congrArg (· + 1) hx), q61 (by intro e; have := (adm hx h).2; rw [e,wt2] at this; omega) hs.2⟩
      · simp only [if_neg h]; have mem := small hx h
        have H := ft x mem
        change f x ∈ forms (q1 false 28) (w-1) at H
        rw [show w-1 = w+1-2 by omega] at H
        exact ⟨q25 (k:=w+1) (by omega) H,fm x mem⟩
end
end A373516Check

namespace A373516Check
open OMA.S_oeis_a373516
lemma q47 {x : ℕ} (hx : x ≠ 0) : Below 0 x ∧ (x ≠ 1 → Below 1 x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have ne : (kids x).Nonempty := by rw [Finset.nonempty_iff_ne_empty]; exact fun h => hx (kids.injective (h.trans q5.symm))
    obtain ⟨i,hi⟩ := ne
    constructor
    · by_cases h : i = 0
      · exact .direct (h ▸ hi)
      · exact .via hi (ih _ (q18 hi) h).1
    · intro h1
      obtain ⟨j,hj,hj0⟩ : ∃ j ∈ kids x, j ≠ 0 := by
        by_contra! h
        apply h1; apply kids.injective; rw [kids1]; apply Finset.Subset.antisymm
        · intro j hj; exact Finset.mem_singleton.mpr (h j hj)
        · exact Finset.singleton_subset_iff.mpr (h i hi ▸ hi)
      by_cases h : j = 1
      · exact .direct (h ▸ hj)
      · exact .via hj ((ih _ (q18 hj) hj0).2 h)
def q12 (d : ℕ) := d = 0 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ 8 ≤ d
lemma q62 {d} (h : q12 d) : ∃ m n : ℕ, d = 3*m+5*n := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases h with h|h|h|h|h
    · exact ⟨0,0,by omega⟩
    · exact ⟨1,0,by omega⟩
    · exact ⟨0,1,by omega⟩
    · exact ⟨2,0,by omega⟩
    · by_cases hd : d < 11
      · interval_cases d <;> first | exact ⟨1,1,rfl⟩ | exact ⟨3,0,rfl⟩ | exact ⟨0,2,rfl⟩
      · obtain ⟨m,n,hm⟩ := ih (d-3) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
        exact ⟨m+1,n,by omega⟩
lemma q77 {x : ℕ} (L : List ℕ) (h : ∀ i ∈ L, Below i x) :
    q12 (L.map wt).sum ∨ ((L.map wt).sum = 7 ∧ Below 2 x) := by
  induction L with
  | nil => exact Or.inl (Or.inl rfl)
  | cons i L ih =>
    have H := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons,List.sum_cons]; by_cases hi : wt i ≤ 7
    · rcases q73 (by omega : wt i ≤ 8) with rfl|rfl|rfl <;> simp only [wt0,wt1,wt2,q12] at * <;> have := h _ List.mem_cons_self <;> grind
    · left; unfold q12; omega

def Att (x n : ℕ) := ∃ c, q0 c = x ∧ contentsLength c + 3 = n
lemma q26 {x d} (h0 : x ≠ 0) (h1 : x ≠ 1) : Att x (wt x+d) ↔ q12 d ∨ (d=7 ∧ Below 2 x) := by
  rw [Att,q20]; constructor
  · rintro ⟨L,hL,he⟩; have := q77 L hL; simpa only [Nat.add_left_cancel he] using this
  · rintro (h|⟨rfl,h⟩)
    · obtain ⟨m,n,eq⟩ := q62 h
      refine ⟨List.replicate m 0 ++ List.replicate n 1,?_,?_⟩
      · intro i hi; rw [List.mem_append] at hi; rcases hi with hi|hi
        · exact (List.eq_of_mem_replicate hi) ▸ (q47 h0).1
        · exact (List.eq_of_mem_replicate hi) ▸ (q47 h0).2 h1
      · simp [wt0,wt1,eq,Nat.mul_comm]
    · exact ⟨[2],by simpa using h,by simp [wt2]⟩
lemma q54 (n) : Att 0 n ↔ n = 3 := by
  rw [Att,q20]; constructor
  · rintro ⟨L,hL,eq⟩; cases L with
    | nil => simpa [wt0] using eq.symm
    | cons i L => exact False.elim (Nat.not_lt_zero _ (q33 (hL _ List.mem_cons_self)))
  · rintro rfl; exact ⟨[],by simp,by simp [wt0]⟩
lemma q91 (n) : Att 1 n ↔ ∃ m, n = 5+3*m := by
  rw [Att,q20]; constructor
  · rintro ⟨L,hL,eq⟩; have all0 (i) (hi : i ∈ L) : i = 0 := by have := q33 (hL i hi); omega
    have H : L.map wt = List.replicate L.length 3 := by
      rw [← List.length_map (f:=wt) (as:=L)]; apply List.eq_replicate_of_mem; intro j hj; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj; rw [all0 _ hi,wt0]
    exact ⟨L.length,by simpa [wt1,H,Nat.mul_comm] using eq.symm⟩
  · rintro ⟨m,rfl⟩; refine ⟨List.replicate m 0,?_,by simp [wt0,wt1,Nat.mul_comm]⟩
    intro i hi; have e := List.eq_of_mem_replicate hi; subst i; exact (q47 (by decide : 1 ≠ 0)).1
end A373516Check

namespace A373516Check
open OMA.S_oeis_a373516
lemma q37 (n) : a n = {x | Att x (n+1)}.ncard := by
  rw [q63]; congr 1; ext x; constructor
  · rintro ⟨c,hc,he⟩; exact ⟨c,he,by omega⟩
  · rintro ⟨c,he,hc⟩; exact ⟨c,by omega,he⟩
lemma q38 {x n} (h : Att x n) : wt x ≤ n := by obtain ⟨c,rfl,hc⟩ := h; have := q17 c; omega
lemma q92 : ∃ r, wt r = 27 := by
  by_contra! h
  have e : q1 false 27 = q1 false 28 := by ext x; rw [q2,q2]; have := h x; exact and_congr_left fun _ => by omega
  have H := congrArg Finset.card e
  have a := congrArg Prod.fst (q40 false 19 (by decide)); have b := congrArg Prod.fst (q40 false 20 (by decide))
  change (q1 false 27).card = _ at a; change (q1 false 28).card = _ at b
  rw [a,b,q30.1,q30.2.1] at H; omega
lemma q41 {x n} (hw : wt x+8 ≤ n) (h0 : x ≠ 0) (h1 : x ≠ 1) : Att x n := by
  have H := (q26 (d:=n-wt x) h0 h1).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
  convert! H using 2 <;> omega
lemma q93 (n : ℕ) (hn : 34 ≤ n) : a n ≤ a (n+1) := by
  classical
  choose G spec using q76
  obtain ⟨r,hr⟩ := q92
  let f (x : ℕ) := if hw : 27 ≤ wt x then G (wt x) hw x else if x=1 then r else x
  have large {x} (h : 27 ≤ wt x) : wt (f x) = wt x + 1 ∧ (Below 2 x → Below 2 (f x)) := by simp only [f,dif_pos h]; exact (spec _ h).2 _ rfl
  have sm {x} (h : ¬ 27 ≤ wt x) : wt (f x) ≤ 27 := by simp only [f,dif_neg h]; split <;> omega
  rw [q37,q37]
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ ?_
  · intro x hx; change Att x (n+1) at hx; change Att (f x) (n+1+1)
    by_cases h : 27 ≤ wt x
    · obtain ⟨hw,hm⟩ := large h; have hxw := q38 hx
      let d := n+1-wt x
      have e : n+1 = wt x+d := by dsimp [d]; omega
      have e' : n+1+1 = wt (f x)+d := by omega
      rw [e] at hx; rw [e']; apply (q26 (by rintro H; rw [H,wt0] at hw; omega) (by rintro H; rw [H,wt1] at hw; omega)).mpr
      have old := (q26 (by rintro H; rw [H,wt0] at h; omega) (by rintro H; rw [H,wt1] at h; omega)).mp hx
      exact old.imp_right (fun H => ⟨H.1,hm H.2⟩)
    · have h0 : x ≠ 0 := by rintro rfl; have := (q54 _).mp hx; omega
      by_cases h1 : x = 1
      · rw [show f x = r by simp only [f,dif_neg h,if_pos h1]]; apply q41 (by omega) <;> rintro rfl <;> simp [wt0,wt1] at hr
      · rw [show f x = x by simp only [f,dif_neg h,if_neg h1]]; exact q41 (by omega) h0 h1
  · intro x _ y _ eq
    by_cases h : 27 ≤ wt x <;> by_cases k : 27 ≤ wt y
    · have hh := congrArg wt eq; rw [(large h).1,(large k).1] at hh; have e : wt x = wt y := by omega
      simp only [f,dif_pos h,dif_pos k] at eq
      exact (spec (wt x) h).1 rfl e.symm (by convert! eq using 2)
    · have := large h; have := sm k; rw [eq] at *; omega
    · have := large k; have := sm h; rw [eq] at *; omega
    · simp only [f,dif_neg h,dif_neg k] at eq; split at eq <;> split at eq <;> grind
  · exact (q24 (n+3)).subset fun x hx => by have := q38 hx; change wt x < n+3; omega
end A373516Check

namespace A373516Check
noncomputable section
open Classical OMA.S_oeis_a373516
instance (d : ℕ) : Decidable (q12 d) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))
def fresh (u : Bool) (k : ℕ) := q1 u (k+1) \ q1 u k
lemma q23 {u k x} : x ∈ fresh u k ↔ wt x = k ∧ q9 u x := by
  simp only [fresh,Finset.mem_sdiff,q2]; grind
lemma q78 (u k) : (fresh u k).card = (q1 u (k+1)).card - (q1 u k).card := by
  apply Finset.card_sdiff_of_subset; intro x hx; rw [q2] at *; exact ⟨by omega,hx.2⟩
lemma q57 (k n : ℕ) (hk : 8 ≤ k) :
    ((fresh false k).filter (fun x => Att x n)).card = if k ≤ n ∧ q12 (n-k) then (fresh false k).card else if n=k+7 then (fresh false k).card - (fresh true k).card else 0 := by
  have E {x} (hx : x ∈ fresh false k) : Att x n ↔ k ≤ n ∧ (q12 (n-k) ∨ n=k+7 ∧ Below 2 x) := by
    have h := (q23.mp hx).1
    have H := q26 (x:=x) (d:=n-k) (by rintro rfl; rw [wt0] at h; omega) (by rintro rfl; rw [wt1] at h; omega)
    rw [h] at H
    by_cases hc : k ≤ n
    · rw [Nat.add_sub_of_le hc] at H; grind
    · constructor
      · intro z; have := q38 z; omega
      · grind
  have es {x} (h : x ∈ fresh false k) : x ∈ fresh true k ↔ ¬ Below 2 x := by
    have H := (q23.mp h).1; have e : x ≠ 2 := by rintro rfl; rw [wt2] at H; omega
    rw [q23]; simp [H,q9,e]
  have sub : fresh true k ⊆ fresh false k := fun x hx => q23.mpr ⟨(q23.mp hx).1,Or.inl rfl⟩
  split <;> rename_i h
  · congr 1; ext x; rw [Finset.mem_filter]; exact and_iff_left_of_imp fun hx => (E hx).mpr ⟨h.1,Or.inl h.2⟩
  split <;> rename_i hh
  · rw [← Finset.card_sdiff_of_subset sub]; congr 1; ext x; rw [Finset.mem_filter,Finset.mem_sdiff]; apply and_congr_right; intro hx; rw [E hx,es hx]; grind
  · apply Finset.card_eq_zero.mpr; ext x; simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]; rintro ⟨hx,hz⟩; have := (E hx).mp hz; grind

def tally (k n : ℕ) := ((q1 false k).filter fun x => Att x n).card
lemma q79 (k n : ℕ) : tally (k+1) n = tally k n + ((fresh false k).filter fun x => Att x n).card := by
  have hs : q1 false k ⊆ q1 false (k+1) := by intro x hx; rw [q2] at *; exact ⟨by omega,hx.2⟩
  have H : q1 false (k+1) = q1 false k ∪ fresh false k := (Finset.union_sdiff_of_subset hs).symm
  rw [tally,H,Finset.filter_union,Finset.card_union_of_disjoint]; rfl
  apply Finset.disjoint_left.mpr; intro x hx hy; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_filter.mp hx).1
end
end A373516Check

namespace A373516Check
-- Small-degree prefix computations use a different radix and retain only the low 36 digits.
def R : ℕ := 2^16384
def modN : ℕ := R^36
def q39 (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => let s := q39 a ((n+1)/2)
           (s*s*(if (n+1)%2=0 then 1 else a)) % modN
termination_by n => n
lemma q94 (a n : ℕ) : q39 a n ≡ a^n [MOD modN] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [q39,Nat.ModEq]
    | succ n =>
      rw [q39]; apply Nat.ModEq.trans (Nat.mod_modEq _ _)
      have hh := ih ((n+1)/2) (by omega)
      apply Nat.ModEq.trans ((hh.mul hh).mul (Nat.ModEq.refl _))
      apply congrArg (· % modN)
      rw [← pow_add]; split <;> rename_i h <;> first | rw [mul_one]; congr 1 <;> omega | rw [← pow_succ]; congr 1 <;> omega

def q80 (u : Bool) : ℕ × ℕ :=
  if u then (2,(1+R^5)*(1+R^3)) else (3,(1+R^7)*(1+R^5)*(1+R^3))
def q3 (u : Bool) : ℕ → ℕ × ℕ
  | 0 => q80 u
  | n+1 => let (c,p) := q3 u n
           let d := p / R^(n+6) % R
           (c+d,(p*q39 (1+R^(n+8)) d)%modN)
lemma q88 {p q k : ℕ} (h : p ≡ q [MOD modN]) (hk : k < 36) : p / R^k % R = q / R^k % R := by
  have hd : R^(k+1) ∣ modN := pow_dvd_pow R (by omega : k+1 ≤ 36)
  have H := h.of_dvd hd
  change p % R^(k+1) = q % R^(k+1) at H
  rw [pow_succ] at H; simpa only [Nat.mod_mul_right_div_self] using congrArg (· / R^k) H
lemma q55 (u : Bool) (n : ℕ) (hn : n ≤ 28) (hb : ∀ j < n, (q3 u j).1 < 16384) :
    (q1 u (n+8)).card = (q3 u n).1 ∧ q8 wt R (q1 u (n+8)) ≡ (q3 u n).2 [MOD modN] := by
  induction n with
  | zero => cases u <;> rw [q46] <;> simp [q3,q80,q8,wt0,wt1,wt2,Nat.mul_comm,Nat.mul_assoc,Nat.ModEq]
  | succ n ih =>
    obtain ⟨hc,hp⟩ := ih (by omega) (fun j hj => hb j (by omega))
    have H := q49 u (n+8) R (by omega) (by omega) (by rw [hc]; exact Nat.pow_lt_pow_right (by decide) (hb n (by omega)))
    dsimp only at H; rw [show n+8-2 = n+6 by omega,q88 hp (by omega : n+6 < 36),hc] at H
    rw [q3]; exact ⟨H.1, by rw [H.2]; exact (hp.mul (q94 ..).symm).trans (Nat.mod_modEq ..).symm⟩
lemma q81 (u) : Monotone fun n => (q3 u n).1 := by apply monotone_nat_of_le_succ; intro n; simp only [q3]; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q50 : (q3 true 28).1 < 16384 ∧ (q3 false 28).1 < 16384 := by decide +kernel
lemma q42 (u n) (hn : n ≤ 28) : (q1 u (n+8)).card = (q3 u n).1 := by
  apply (q55 u n hn ?_).1
  intro j hj; apply lt_of_le_of_lt (q81 u (by omega : j ≤ 28)); cases u
  · exact q50.2
  · exact q50.1
end A373516Check

namespace A373516Check
open OMA.S_oeis_a373516
def q43 (n : ℕ) := (if n = 3 then 1 else 0) + (if 5 ≤ n ∧ (n-5)%3=0 then 1 else 0) + (if 7 ≤ n ∧ q12 (n-7) then 1 else 0)
lemma q69 (n) : tally 8 n = q43 n := by
  classical
  have h1 : Att 1 n ↔ 5 ≤ n ∧ (n-5)%3=0 := by
    rw [q91]; constructor
    · rintro ⟨m,rfl⟩; omega
    · intro h; exact ⟨(n-5)/3,by omega⟩
  have h2 : Att 2 n ↔ 7 ≤ n ∧ q12 (n-7) := by
    have h := q26 (d:=n-7) (by decide : 2 ≠ 0) (by decide : 2 ≠ 1)
    have hn : ¬ Below 2 2 := fun z => (Nat.lt_irrefl _) (q33 z)
    simp only [wt2,hn,and_false,or_false] at h
    by_cases hn' : 7 ≤ n
    · simpa only [Nat.add_sub_of_le hn',hn',true_and] using h
    · simp only [hn',false_and,iff_false]; intro z; have := q38 z; rw [wt2] at this; omega
  rw [tally,q46]; simp only [Bool.false_eq_true,if_false]
  have hz : (n=3) ↔ Att 0 n := (q54 n).symm
  unfold q43; simp only [hz,h1.symm,h2.symm]
  by_cases a : Att 0 n <;> by_cases b : Att 1 n <;> by_cases c : Att 2 n <;> simp [Finset.filter_insert,Finset.filter_singleton,a,b,c]

def numT (n : ℕ) : ℕ → ℕ
  | 0 => q43 n
  | j+1 => let k := j+8
           let d (u : Bool) := (q3 u (j+1)).1 - (q3 u j).1
           numT n j + if k ≤ n ∧ q12 (n-k) then d false else if n=k+7 then d false - d true else 0
lemma q95 (n j : ℕ) (hj : j ≤ 28) : tally (j+8) n = numT n j := by
  induction j with
  | zero => exact q69 n
  | succ j ih =>
    have H (u) : (fresh u (j+8)).card = (q3 u (j+1)).1 - (q3 u j).1 := by
      rw [q78,q42 u (j+1) hj,q42 u j (by omega)]
    rw [show j+1+8 = (j+8)+1 by omega,q79,ih (by omega),q57 _ _ (by omega),H,H,numT]
lemma prefA (n) (hn : n ≤ 34) : a n = numT (n+1) 28 := by
  classical
  rw [q37,← q95 _ _ (by decide)]
  let s := (q1 false 36).filter (fun x => Att x (n+1))
  have eq : {x | Att x (n+1)} = (s : Set ℕ) := by
    ext x; change Att x (n+1) ↔ x ∈ s; simp only [s,Finset.mem_filter,q2]; constructor
    · intro h; have := q38 h; exact ⟨⟨by omega,Or.inl rfl⟩,h⟩
    · exact fun h => h.2
  rw [eq,Set.ncard_coe_finset]; rfl
end A373516Check

namespace A373516Check
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q35 : numT 13 28 < numT 12 28 ∧ ∀ j : Fin 22, numT (j.val+13) 28 ≤ numT (j.val+14) 28 := by decide +kernel
end A373516Check
namespace OMA.S_oeis_a373516
open A373516Check
private theorem proved : a 12 < a 11 ∧ ∀ n : ℕ, 11 < n → a n ≤ a (n + 1) := by
  constructor
  · rw [prefA 12 (by decide),prefA 11 (by decide)]; exact q35.1
  · intro n hn; by_cases h : 34 ≤ n
    · exact q93 n h
    · rw [prefA n (by omega),prefA (n+1) (by omega)]
      have H := q35.2 ⟨n-12,by omega⟩
      change numT (n-12+13) 28 ≤ numT (n-12+14) 28 at H
      rwa [show n-12+13 = n+1 by omega,show n-12+14 = n+1+1 by omega] at H
end OMA.S_oeis_a373516

theorem OMA.solution : type_of% @OMA.S_oeis_a373516.main := OMA.S_oeis_a373516.proved
