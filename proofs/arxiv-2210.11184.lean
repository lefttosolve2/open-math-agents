import OMAStatements.S_arxiv_2210_11184

/-!
The remaining strength-one Johnson code with quotient spectrum at indices zero,
two and three does not exist. The proof uses the cubic identity for a single
ground transposition and alternating differences on disjoint swaps.
-/

namespace X1Johnson

open Finset

variable {α : Type*} [DecidableEq α]

def pickSum (k : ℕ) (h : Finset α → ℚ) (s : Finset α) : ℚ :=
  ∑ t ∈ s.powersetCard k, h t

theorem pick_insert (k : ℕ) (h : Finset α → ℚ) (s : Finset α) (a : α) (ha : a ∉ s) :
    pickSum (k+1) h (insert a s) = pickSum (k+1) h s + pickSum k (fun t => h (insert a t)) s := by
  classical
  unfold pickSum
  rw [powersetCard_succ_insert ha, sum_union]
  · congr 1
    apply sum_image
    intro x hx y hy he
    have ax : a ∉ x := fun hx' => ha ((mem_powersetCard.mp hx).1 hx')
    have ay : a ∉ y := fun hy' => ha ((mem_powersetCard.mp hy).1 hy')
    simpa [ax, ay] using congrArg (fun t : Finset α => t.erase a) he
  · rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht'
    exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))

@[simp] theorem pick_zero (h : Finset α → ℚ) (s : Finset α) : pickSum 0 h s = h ∅ := by simp [pickSum]

theorem pick_one (h : Finset α → ℚ) (s : Finset α) : pickSum 1 h s = ∑ i ∈ s, h {i} := by
  simp [pickSum, powersetCard_one]

theorem pick_single_large (k : ℕ) (h : Finset α → ℚ) (a : α) (hk : 1 < k) :
    pickSum k h {a} = 0 := by
  unfold pickSum
  rw [powersetCard_eq_empty.mpr (by simpa using hk), sum_empty]

theorem pick_pair_values (h : Finset α → ℚ) (a b c d : α)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    pickSum 2 h {a,b,c,d} = h {a,b} + h {a,c} + h {a,d} + h {b,c} + h {b,d} + h {c,d} := by
  simp [pick_insert, pick_one, pick_single_large, ab, ac, ad, bc, bd, cd] <;> abel

theorem pick_triple_values (h : Finset α → ℚ) (a b c d : α)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    pickSum 3 h {a,b,c,d} = h {a,b,c} + h {a,b,d} + h {a,c,d} + h {b,c,d} := by
  simp [pick_insert, pick_one, pick_single_large, ab, ac, ad, bc, bd, cd] <;> abel

def alt3 (k : Bool → Bool → Bool → ℚ) : ℚ :=
  k false false false - k false false true - k false true false + k false true true -
  k true false false + k true false true + k true true false - k true true true

theorem alt3_sub (k l : Bool → Bool → Bool → ℚ) :
    alt3 (fun a b c => k a b c - l a b c) = alt3 k - alt3 l := by unfold alt3; ring

theorem alt3_linear (a b c : Bool → ℚ) : alt3 (fun i j k => a i + b j + c k) = 0 := by
  unfold alt3
  ring

theorem alt3_cube (a b c : Bool → ℚ) : alt3 (fun i j k => (a i + b j + c k)^3) =
    6 * (a false - a true) * (b false - b true) * (c false - c true) := by
  unfold alt3
  ring

theorem transition_cube (p q : ℚ) (a b : Fin 3) (h : ¬ (a = 0 ∧ b = 2) ∧ ¬ (a = 2 ∧ b = 0)) :
    let score (i : Fin 3) : ℚ := if i = 0 then p+q else if i = 1 then p else 0
    let f (i : Fin 3) : ℚ := if i = 0 then 1 else 0
    let t := score a - score b
    t^3 = p^2*t + q*(q^2-p^2)*(f a-f b) := by
  fin_cases a <;> fin_cases b <;> first | exact False.elim (h.1 ⟨rfl,rfl⟩) | exact False.elim (h.2 ⟨rfl,rfl⟩) | norm_num <;> ring

theorem sparse_moment (N x v w : ℚ) (hN : 6 < N) (h : N*x+v+w=0)
    (h3 : (N-2)*x^3+(x+v)^3+(x+w)^3=0) : x=0 := by
  have haux : (N-2)*x*(3*v*w-N*(N-1)*x^2)=0 := by
    linear_combination h3 - (v^2-v*w+w^2+3*x*(v+w)+3*x^2 -
      N*x*(v+w+3*x)+N^2*x^2)*h
  rcases mul_eq_zero.mp haux with hzero | hz
  · rcases mul_eq_zero.mp hzero with h' | h'
    · linarith
    · exact h'
  · by_contra hn
    have contra : 3*(v-w)^2 = N*(4-N)*x^2 := by
      linear_combination 3*(v+w-N*x)*h - 4*hz
    have pos : 0 < N*(N-4)*x^2 := mul_pos (by nlinarith) (sq_pos_of_ne_zero hn)
    nlinarith [sq_nonneg (v-w)]

end X1Johnson

namespace X1Johnson

open Finset
variable {α : Type*} [DecidableEq α]

def moment (k : ℕ) (d : α → ℚ) (f : ℚ → ℚ) (z : ℚ) (s : Finset α) : ℚ :=
  pickSum k (fun t => f (z+∑ i ∈ t, d i)) s

theorem moment_insert (k : ℕ) (d : α → ℚ) (f : ℚ → ℚ) (z : ℚ) (s : Finset α)
    (i : α) (hi : i ∉ s) : moment (k+1) d f z (insert i s) =
      moment (k+1) d f z s + moment k d f (z+d i) s := by
  unfold moment
  rw [pick_insert _ _ _ _ hi]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hn : i ∉ t := fun hit => hi ((mem_powersetCard.mp ht).1 hit)
  simp [sum_insert hn, add_assoc]

theorem moment_constant (k : ℕ) (d : α → ℚ) (f : ℚ → ℚ) (z x : ℚ) (s : Finset α)
    (he : ∀ i ∈ s, d i = x) : moment k d f z s = (s.card.choose k : ℚ)*f (z+k*x) := by
  unfold moment pickSum
  calc
    _ = ∑ _ ∈ s.powersetCard k, f (z+k*x) := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hs,hk⟩ := mem_powersetCard.mp ht
      have hh : (∑ i ∈ t, d i) = ∑ _ ∈ t, x := sum_congr rfl (fun i hi => he i (hs hi))
      simp [hh,hk]
    _ = _ := by simp [card_powersetCard]

theorem moment_two (s : Finset α) (i j : α) (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s)
    (d : α → ℚ) (f : ℚ → ℚ) (x : ℚ) (he : ∀ k ∈ s, d k = x) :
    moment 3 d f 0 (insert i (insert j s)) =
      (s.card.choose 3 : ℚ)*f (3*x) + (s.card.choose 2 : ℚ)*(f (d j+2*x) + f (d i+2*x)) +
        s.card * f (d i+d j+x) := by
  have hn : i ∉ insert j s := by simp [hij,hi]
  rw [moment_insert 2 _ _ _ _ _ hn, moment_insert 2 _ _ _ _ _ hj,
    moment_insert 1 _ _ _ _ _ hj]
  simp only [moment_constant _ _ _ _ x s he, Nat.choose_one_right]
  push_cast
  simp only [zero_add, one_mul]
  ring

theorem three_moments_sparse (m x v w : ℚ) (hm : 4 < m)
    (h1 : m*(m-1)*(m-2)/6*(3*x)+m*(m-1)/2*((3*x+v)+(3*x+w))+m*(3*x+v+w)=0)
    (h3 : m*(m-1)*(m-2)/6*(3*x)^3+m*(m-1)/2*((3*x+v)^3+(3*x+w)^3)+m*(3*x+v+w)^3=0) : x=0 := by
  have one : m*(m+1)/2*((m+2)*x+v+w)=0 := by linear_combination h1
  have h : (m+2)*x+v+w=0 := (mul_eq_zero.mp one).resolve_left (by positivity)
  have three : (m-1)*(m-4)/2*(m*x^3+(x+v)^3+(x+w)^3)=0 := by
    linear_combination h3 - ((m+2)*x+v+w)*((m+2)*x+v+w)*h -
      (3*(m-1))*(m*x^2+(x+v)^2+(x+w)^2)*h
  have hm4 : 0 < m-4 := by linarith
  have hm1 : 0 < m-1 := by linarith
  have hq := (mul_eq_zero.mp three).resolve_left (ne_of_gt (div_pos (mul_pos hm1 hm4) (by norm_num)))
  apply sparse_moment (m+2) x v w (by linarith) h
  convert hq using 1 <;> ring

theorem choose_casts (m : ℕ) (hm : 2 ≤ m) :
    (m.choose 2 : ℚ) = (m : ℚ)*(m-1)/2 ∧
    (m.choose 3 : ℚ) = (m : ℚ)*(m-1)*(m-2)/6 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have h := Nat.choose_succ_right_eq (2+k) 1
  have h' := Nat.choose_succ_right_eq (2+k) 2
  rw [Nat.choose_one_right] at h
  have hh : 2+k-1=k+1 := by omega
  have hh' : 2+k-2=k := by omega
  rw [hh] at h
  rw [hh'] at h'
  obtain ⟨h1,h2⟩ : ((2+k).choose 2 : ℚ)*2 = (2+(k:ℚ))*(k+1) ∧
      ((2+k).choose 3 : ℚ)*3 = ((2+k).choose 2 : ℚ)*k := by exact ⟨by exact_mod_cast h, by exact_mod_cast h'⟩
  push_cast
  constructor
  · linarith
  · linear_combination (k:ℚ)/6*h1 + 1/3*h2

end X1Johnson

namespace X1Johnson
open Finset
variable {α : Type*} [DecidableEq α]

/-- Three disjoint pairs of unequal entries are prohibited. -/
def NoThree (s : Finset α) (d : α → ℚ) : Prop :=
  ∀ a b c e u v : α, [a,b,c,e,u,v].Nodup →
    (∀ i ∈ [a,b,c,e,u,v], i ∈ s) → d a ≠ d b → d c ≠ d e → d u = d v

theorem almost_constant (s : Finset α) (hs : 7 ≤ s.card) (d : α → ℚ) (hn : NoThree s d) :
    ∃ x : ℚ, (s.filter (fun i => d i ≠ x)).card ≤ 2 := by
  classical
  by_cases good : ∃ x : ℚ, 3 ≤ (s.filter (fun i => d i = x)).card
  · obtain ⟨x,hx⟩ := good
    refine ⟨x, ?_⟩
    by_contra! many
    obtain ⟨a,c,u,ha,hc,hu,hac,hau,hcu⟩ := two_lt_card_iff.mp hx
    obtain ⟨b,e,v,hb,he,hv,hbe,hbv,hev⟩ := two_lt_card_iff.mp many
    simp only [mem_filter] at ha hc hu hb he hv
    have hnod : [a,b,c,e,u,v].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or, and_true]
      grind
    have hmem : ∀ i ∈ [a,b,c,e,u,v], i ∈ s := by simpa using And.intro ha.1 ⟨hb.1,hc.1,he.1,hu.1,hv.1⟩
    have := hn a b c e u v hnod hmem (by grind) (by grind)
    grind
  · have pick (z : Finset α) (hz : z ⊆ s) (sz : 3 ≤ z.card) : ∃ a ∈ z, ∃ b ∈ z, d a ≠ d b := by
      by_contra! h
      obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < z.card)
      apply good
      refine ⟨d i, le_trans sz (card_le_card ?_)⟩
      exact fun j hj => mem_filter.mpr ⟨hz hj,h j hj i hi⟩
    obtain ⟨a,ha,b,hb,hab⟩ := pick s (Subset.refl s) (by omega)
    let t := (s.erase a).erase b
    have ht : t ⊆ s := (erase_subset ..).trans (erase_subset ..)
    have hct : s.card ≤ t.card+2 := by
      have := pred_card_le_card_erase (s := s) (a := a)
      have := pred_card_le_card_erase (s := s.erase a) (a := b)
      dsimp [t]
      omega
    obtain ⟨c,hc,e,he,hce⟩ := pick t ht (by omega)
    let r := (t.erase c).erase e
    have hr : r ⊆ t := (erase_subset ..).trans (erase_subset ..)
    have hcr : t.card ≤ r.card+2 := by
      have := pred_card_le_card_erase (s := t) (a := c)
      have := pred_card_le_card_erase (s := t.erase c) (a := e)
      dsimp [r]
      omega
    obtain ⟨u,hu,v,hv,huv⟩ := pick r (hr.trans ht) (by omega)
    simp only [r,t,mem_erase] at hc he hu hv
    have hnod : [a,b,c,e,u,v].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or, and_true]
      grind
    exact False.elim (huv (hn a b c e u v hnod (by simp; grind) hab hce))

theorem sparse_row (s : Finset α) (hs : 7 ≤ s.card) (d : α → ℚ) (hn : NoThree s d)
    (one : moment 3 d id 0 s = 0) (three : moment 3 d (fun t => t^3) 0 s = 0) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ d a + d b = 0 ∧ ∀ i ∈ s, i ≠ a → i ≠ b → d i = 0 := by
  classical
  obtain ⟨x,hx⟩ := almost_constant s hs d hn
  obtain ⟨t,hbt,hts,ht⟩ := exists_subsuperset_card_eq (filter_subset (fun i => d i ≠ x) s) hx (by omega : 2 ≤ s.card)
  obtain ⟨a,b,hab,htab⟩ := card_eq_two.mp ht
  subst t
  have ha : a ∈ s := hts (by simp)
  have hb : b ∈ s := hts (by simp)
  let r := (s.erase a).erase b
  have sa : a ∉ r := by simp [r]
  have sb : b ∉ r := by simp [r]
  have heq : insert a (insert b r) = s := by simp [r, hb, ha, Ne.symm hab]
  have hc : r.card+2 = s.card := by
    rw [← heq]
    simp [sa,sb,hab]
  have hh (i : α) (h : i ∈ r) : d i = x := by
    have h' := h
    simp only [r,mem_erase] at h'
    by_contra hne
    have := hbt (mem_filter.mpr ⟨h'.2.2,hne⟩)
    simp_all
  have h1 := moment_two r a b hab sa sb d id x hh
  have h3 := moment_two r a b hab sa sb d (fun t => t^3) x hh
  rw [heq,one] at h1
  rw [heq,three] at h3
  obtain ⟨h2b,h3b⟩ := choose_casts r.card (by omega)
  rw [h2b,h3b] at h1 h3
  simp only [id_eq] at h1
  have hm : (4:ℚ) < r.card := by exact_mod_cast (show 4 < r.card by omega)
  have zero := three_moments_sparse r.card x (d b-x) (d a-x) hm (by linear_combination -h1) (by linear_combination -h3)
  subst x
  have sumzero : d a+d b=0 := by
    have he : ((r.card:ℚ)*(r.card+1)/2)*(d a+d b)=0 := by linear_combination -h1
    have hm0 : (0:ℚ)<r.card := by linarith
    exact (mul_eq_zero.mp he).resolve_left (ne_of_gt (div_pos (mul_pos hm0 (by linarith)) (by norm_num)))
  refine ⟨a,ha,b,hb,hab,sumzero,?_⟩
  intro i hi ia ib
  exact hh i (by simp [r,hi,ia,ib])

end X1Johnson

namespace X1Johnson
open Finset
variable {α : Type*} [DecidableEq α]

def levelValue (p q : ℚ) (z : Fin 3) : ℚ := if z=0 then p+q else if z=1 then p else 0

def indicator (z i : Fin 3) : ℚ := if z=i then 1 else 0

def difference (f : Finset α → ℚ) (i j : α) (s : Finset α) : ℚ := f (insert i s)-f (insert j s)

theorem pick_difference (k : ℕ) (h : Finset α → ℚ) (s : Finset α) (i j : α) (hi : i ∉ s) (hj : j ∉ s) :
    difference (pickSum (k+1) h) i j s = pickSum k (difference h i j) s := by
  unfold difference
  rw [pick_insert _ _ _ _ hi,pick_insert _ _ _ _ hj]
  simp [pickSum, sum_sub_distrib]

theorem pick_pair_three (h : Finset α → ℚ) (a b c : α) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    pickSum 2 h {a,b,c} = h {a,b} + h {a,c} + h {b,c} := by
  simp [pick_insert, pick_one, pick_single_large, hab,hac,hbc] <;> abel

theorem alt3_pairs (h : Finset α → ℚ) (a b c : Bool → α)
    (hab : ∀ i j, a i ≠ b j) (hac : ∀ i j, a i ≠ c j) (hbc : ∀ i j, b i ≠ c j) :
    alt3 (fun i j k => pickSum 2 h {a i,b j,c k}) = 0 := by
  simp only [pick_pair_three h _ _ _ (hab _ _) (hac _ _) (hbc _ _), alt3]
  ring

theorem cube_prohibits_three (s : Finset α) (d : α → ℚ) (h : Finset α → ℚ) (P Q : ℚ)
    (eqn : ∀ t ∈ s.powersetCard 3,
      (∑ i ∈ t, d i)^3 = P*(∑ i ∈ t, d i) + Q*pickSum 2 h t) : NoThree s d := by
  intro a b c e u v nod contain ab ce
  let A : Bool → α := fun i => if i then b else a
  let B : Bool → α := fun i => if i then e else c
  let C : Bool → α := fun i => if i then v else u
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,or_false,not_or,and_true] at nod
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at contain
  have hAB : ∀ i j, A i ≠ B j := by intro i j; cases i <;> cases j <;> simp [A,B] <;> grind
  have hAC : ∀ i j, A i ≠ C j := by intro i j; cases i <;> cases j <;> simp [A,C] <;> grind
  have hBC : ∀ i j, B i ≠ C j := by intro i j; cases i <;> cases j <;> simp [B,C] <;> grind
  have identities (i j k : Bool) : (d (A i)+d (B j)+d (C k))^3 =
      P*(d (A i)+d (B j)+d (C k)) + Q*pickSum 2 h {A i,B j,C k} := by
    have ss : {A i,B j,C k} ⊆ s := by
      simp only [insert_subset_iff,singleton_subset_iff]; cases i <;> cases j <;> cases k <;> simp [A,B,C] <;> grind
    have card : ({A i,B j,C k} : Finset α).card = 3 := Finset.card_triple_eq_three_iff.mpr ⟨hAB _ _,hAC _ _,hBC _ _⟩
    simpa [hAB i j,hAC i k,hBC j k,add_assoc] using eqn _ (mem_powersetCard.mpr ⟨ss,card⟩)
  have hv := congrArg alt3 (funext (fun i => funext (fun j => funext (identities i j))))
  rw [alt3_cube (fun i => d (A i)) (fun j => d (B j)) (fun k => d (C k))] at hv
  have zero := alt3_pairs h A B C hAB hAC hBC
  have lin := alt3_linear (d ∘ A) (d ∘ B) (d ∘ C)
  have van : 6*(d a-d b)*(d c-d e)*(d u-d v)=0 := by
    dsimp [alt3,Function.comp_def,A,B,C] at hv zero lin
    linear_combination hv + Q*zero + P*lin
  rcases mul_eq_zero.mp van with h' | h'
  · exact False.elim ((mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ab)) (sub_ne_zero.mpr ce)) h')
  · exact sub_eq_zero.mp h'

theorem cubic_boundary_rows (s : Finset α) (hs : 7 ≤ s.card) (d : α → ℚ) (F : Finset α → ℚ)
    (h : Finset α → ℚ) (P Q : ℚ) (hF : ∀ t ∈ s.powersetCard 3, F t = pickSum 2 h t)
    (eqn : ∀ t ∈ s.powersetCard 3, (∑ i ∈ t, d i)^3 = P*(∑ i ∈ t, d i) + Q*F t)
    (one : moment 3 d id 0 s = 0) (zero : pickSum 3 F s = 0) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ d a+d b=0 ∧ ∀ i ∈ s, i ≠ a → i ≠ b → d i=0 := by
  apply sparse_row s hs d (cube_prohibits_three s d h P Q (fun t ht => by rw [← hF t ht]; exact eqn t ht)) one
  unfold moment pickSum at *
  simp only [zero_add,id_eq] at *
  calc
    _ = ∑ t ∈ s.powersetCard 3, (P*(∑ i ∈ t, d i)+Q*F t) := sum_congr rfl eqn
    _ = 0 := by rw [sum_add_distrib,← mul_sum,← mul_sum,one,zero]; ring

end X1Johnson

namespace X1Johnson
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

def outside (i j : α) := (univ.erase i).erase j

@[simp] theorem mem_outside {i j v : α} : v ∈ outside i j ↔ v ≠ j ∧ v ≠ i := by simp [outside]

theorem outside_card (i j : α) (h : i ≠ j) : (outside i j).card+2=Fintype.card α := by
  have hj : j ∈ (univ.erase i : Finset α) := by simp [Ne.symm h]
  have h1 := card_erase_add_one hj
  have h2 := card_erase_add_one (mem_univ i)
  dsimp [outside]
  rw [card_univ] at h2
  omega

def Twins (f : Finset α → ℚ) (i j : α) : Prop := ∀ s : Finset α, s.card=3 →
    i ∉ s → j ∉ s → f (insert i s)=f (insert j s)

theorem twins_refl (f : Finset α → ℚ) (i : α) : Twins f i i := by intro s h hi hj; rfl

theorem twins_symm {f : Finset α → ℚ} {i j : α} (h : Twins f i j) : Twins f j i := by
  intro s hs hj hi
  exact (h _ hs hi hj).symm

theorem twins_trans {f : Finset α → ℚ} {i j k : α} (hij : Twins f i j) (hjk : Twins f j k) : Twins f i k := by
  by_cases ei : i=j
  · simpa [ei] using hjk
  by_cases ej : j=k
  · simpa [ej] using hij
  by_cases ek : i=k
  · subst k; exact twins_refl f i
  intro s hs hi hk
  by_cases hj : j ∈ s
  · let t := s.erase j
    have ht : t.card = 2 := by simp [t,hj,hs]
    have nt : j ∉ t := notMem_erase _ _
    have it : i ∉ t := fun h => hi (mem_of_mem_erase h)
    have kt : k ∉ t := fun h => hk (mem_of_mem_erase h)
    have h1 := hjk (insert i t) (by simp [it,ht]) (by simp [Ne.symm ei,nt]) (by simp [Ne.symm ek,kt])
    have h2 := hij (insert k t) (by simp [kt,ht]) (by simp [ek,it]) (by simp [ej,nt])
    rw [← insert_erase hj]
    simpa only [insert_comm] using h1.trans (by simpa only [insert_comm] using h2)
  · exact (hij s hs hi hj).trans (hjk s hs hj hk)

theorem twins_dichotomy (f g : Finset α → ℚ) (h : ∀ i j, Twins f i j ∨ Twins g i j) :
    (∀ i j, Twins f i j) ∨ ∀ i j, Twins g i j := by
  classical
  by_cases hf : ∀ i j, Twins f i j
  · exact Or.inl hf
  push_neg at hf
  obtain ⟨i,j,hij⟩ := hf
  have gij := (h i j).resolve_left hij
  have universal (k : α) : Twins g i k := by
    rcases h i k with fik | gik
    · rcases h k j with fkj | gkj
      · exact (hij (twins_trans fik fkj)).elim
      · exact twins_trans gij (twins_symm gkj)
    · exact gik
  exact Or.inr (fun u v => twins_trans (twins_symm (universal u)) (universal v))

structure Palette (α : Type*) [Fintype α] [DecidableEq α] where
  L : Finset α → Fin 3
  p : ℚ
  q : ℚ
  hp : 0 < p
  hq : q ≠ 0
  hu : p+q ≠ 0
  edge : ∀ (s : Finset α) (i j : α), s.card=3 → i ∉ s → j ∉ s →
    ¬ (L (insert i s)=0 ∧ L (insert j s)=2) ∧ ¬ (L (insert i s)=2 ∧ L (insert j s)=0)
  triples : ∀ z : Fin 3 → ℚ, ∃ h : Finset α → ℚ, ∀ s : Finset α, s.card=4 → z (L s)=pickSum 3 h s
  weights : Finset α → ℚ
  pairs : ∀ s : Finset α, s.card=4 → levelValue p q (L s) = pickSum 2 weights s
  balance : ∀ i j : α, i≠j →
    pickSum 3 (difference (fun s => indicator (L s) 0) i j) (outside i j)=0 ∧
    pickSum 3 (difference (fun s => levelValue p q (L s)) i j) (outside i j)=0
  mixed : ∀ k : Fin 3, k=0 ∨ k=2 → ¬ ∀ i j : α, Twins (fun s => indicator (L s) k) i j

variable (P : Palette α)

def Palette.w (i j : α) : ℚ := P.weights {i,j}

theorem Palette.w_symm (i j : α) : P.w i j = P.w j i := by rw [Palette.w,Palette.w,pair_comm]

theorem Palette.diff_score {i j : α} {s : Finset α} (hs : s.card=3) (hi : i ∉ s) (hj : j ∉ s) :
    difference (fun t => levelValue P.p P.q (P.L t)) i j s = ∑ a ∈ s, (P.w i a-P.w j a) := by
  have eq1 := P.pairs (insert i s) (by simp [hi,hs])
  have eq2 := P.pairs (insert j s) (by simp [hj,hs])
  calc
    _ = difference (pickSum 2 P.weights) i j s := congrArg₂ (·-·) eq1 eq2
    _ = _ := by rw [pick_difference 1 _ _ _ _ hi hj,pick_one]; rfl

def Palette.Row (i j : α) : Prop :=
  ∃ a ∈ outside i j, ∃ b ∈ outside i j, a≠b ∧ (P.w i a-P.w j a)+(P.w i b-P.w j b)=0 ∧
    ∀ k ∈ outside i j, k≠a → k≠b → P.w i k-P.w j k=0

theorem Palette.row (hn : 9 ≤ Fintype.card α) (i j : α) (hij : i≠j) : P.Row i j := by
  let d := fun v => P.w i v-P.w j v
  let f := fun s => indicator (P.L s) 0
  let u := outside i j
  have hc := outside_card i j hij
  have facts (t : Finset α) (ht : t ∈ u.powersetCard 3) : t.card=3 ∧ i ∉ t ∧ j ∉ t := by
    obtain ⟨ht',sz⟩ := mem_powersetCard.mp ht
    exact ⟨sz,fun h => (mem_outside.mp (ht' h)).2 rfl, fun h => (mem_outside.mp (ht' h)).1 rfl⟩
  obtain ⟨H,hH⟩ := P.triples (fun z => indicator z 0)
  have zero := (P.balance i j hij).1
  have one := (P.balance i j hij).2
  apply cubic_boundary_rows u (by dsimp [u]; omega) d (difference f i j) (difference H i j)
    (P.p^2) (P.q*(P.q^2-P.p^2))
  · intro t ht
    obtain ⟨ct,ni,nj⟩ := facts t ht
    rw [← pick_difference 2 _ _ _ _ ni nj]
    exact congrArg₂ (·-·) (hH _ (by simp [ct,ni])) (hH _ (by simp [ct,nj]))
  · intro t ht
    obtain ⟨ct,ni,nj⟩ := facts t ht
    rw [← P.diff_score ct ni nj]
    exact transition_cube P.p P.q _ _ (P.edge _ _ _ ct ni nj)
  · calc
      _ = pickSum 3 (difference (fun s => levelValue P.p P.q (P.L s)) i j) u := by
        apply sum_congr rfl
        intro t ht
        obtain ⟨ct,ni,nj⟩ := facts t ht
        simpa only [id_eq,zero_add] using (P.diff_score ct ni nj).symm
      _ = 0 := one
  · exact zero

end X1Johnson

namespace X1Johnson
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem sum_pair_support (u t : Finset α) (hu : t ⊆ u) (d : α → ℚ) {a b : α} (ab : a≠b)
    (he : ∀ i ∈ u, i≠a → i≠b → d i=0) : (∑ i ∈ t, d i) =
      (if a∈t then d a else 0) + (if b∈t then d b else 0) := by
  calc
    _ = ∑ i ∈ t, ((if i=a then d a else 0)+(if i=b then d b else 0)) := by
      apply sum_congr rfl
      intro i hi
      by_cases ia : i=a
      · subst i; simp [ab]
      by_cases ib : i=b
      · subst i; simp [Ne.symm ab]
      simp [ia,ib,he _ (hu hi) ia ib]
    _ = _ := by simp [sum_add_distrib]

theorem local_square (p q : ℚ) (a b k : Fin 3) (h : ¬ (a=0 ∧ b=2) ∧ ¬ (a=2 ∧ b=0))
    (hk : k=0 ∨ k=2) (hne : indicator a k ≠ indicator b k) :
    (levelValue p q a-levelValue p q b)^2 = (if k=0 then q else p)^2 := by
  have nz : (2:Fin 3)≠0 := by decide
  rcases hk with rfl | rfl <;> fin_cases a <;> fin_cases b <;>
    first | exact False.elim (h.1 ⟨rfl,rfl⟩) | exact False.elim (h.2 ⟨rfl,rfl⟩) |
      exact False.elim (hne rfl) | norm_num [levelValue,nz] <;> ring

theorem rows_only_square (P : Palette α) (hn : 9 ≤ Fintype.card α) (i j : α) (ij : i ≠ j) :
    ∃ r : ℚ, ∀ s : Finset α, s.card=3 → i ∉ s → j ∉ s →
      let t := difference (fun X => levelValue P.p P.q (P.L X)) i j s
      t=0 ∨ t^2=r^2 := by
  obtain ⟨a,ha,b,hb,ab,bal,he⟩ := P.row hn i j ij
  refine ⟨P.w i a-P.w j a,?_⟩
  intro s hs ni nj
  rw [P.diff_score hs ni nj]
  have sub : s ⊆ outside i j := fun k hk => mem_outside.mpr ⟨fun e => nj (e ▸ hk),fun e => ni (e ▸ hk)⟩
  rw [sum_pair_support _ _ sub _ ab he]
  have alt : P.w i b-P.w j b= -(P.w i a-P.w j a) := by linarith
  by_cases h1 : a∈s <;> by_cases h2 : b∈s <;> simp [h1,h2,alt] <;> right <;> ring

theorem Palette.equal_gaps (P : Palette α) (hn : 9 ≤ Fintype.card α) : P.q=P.p := by
  by_contra no
  have hsq : P.q^2 ≠ P.p^2 := by
    intro h
    have hh : (P.q-P.p)*(P.p+P.q)=0 := by linear_combination h
    exact no (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right P.hu))
  let f := fun k : Fin 3 => fun s => indicator (P.L s) k
  have tw (i j : α) : Twins (f 0) i j ∨ Twins (f 2) i j := by
    by_cases ij : i=j
    · subst j; exact Or.inl (twins_refl _ _)
    obtain ⟨r,hr⟩ := rows_only_square P hn i j ij
    have crossing (k : Fin 3) (hk : k=0 ∨ k=2) (hnk : ¬ Twins (f k) i j) :
        r^2=(if k=0 then P.q else P.p)^2 := by
      unfold Twins at hnk
      push_neg at hnk
      obtain ⟨s,hs,ni,nj,unequal⟩ := hnk
      have e := local_square P.p P.q _ _ k (P.edge s i j hs ni nj) hk unequal
      rcases hr s hs ni nj with hzero | hit
      · change levelValue _ _ _-levelValue _ _ _=0 at hzero
        rw [hzero,zero_pow (by decide : 2≠0)] at e
        have nz : (if k=0 then P.q else P.p)≠0 := by split <;> first | exact P.hq | exact ne_of_gt P.hp
        exact (pow_ne_zero 2 nz e.symm).elim
      · exact hit.symm.trans e
    by_cases h0 : Twins (f 0) i j
    · exact Or.inl h0
    · right
      by_contra h2
      have c0 := crossing 0 (Or.inl rfl) h0
      have c2 := crossing 2 (Or.inr rfl) h2
      norm_num [show (2:Fin 3)≠0 by decide] at c0 c2
      exact hsq (c0.symm.trans c2)
  rcases twins_dichotomy (f 0) (f 2) tw with h0 | h2
  · exact P.mixed 0 (Or.inl rfl) h0
  · exact P.mixed 2 (Or.inr rfl) h2

theorem Palette.row_regular (P : Palette α) (hn : 9 ≤ Fintype.card α) (i j : α) :
    (∑ k ∈ univ.erase i, P.w i k) = ∑ k ∈ univ.erase j, P.w j k := by
  by_cases ij : i=j
  · simp [ij]
  obtain ⟨a,ha,b,hb,ab,hbal,he⟩ := P.row hn i j ij
  have hh := sum_pair_support _ _ (Subset.refl (outside i j)) _ ab he
  rw [if_pos ha,if_pos hb,hbal,sum_sub_distrib] at hh
  have uj : j∈(univ.erase i : Finset α) := by simp [Ne.symm ij]
  have ui : i∈(univ.erase j : Finset α) := by simp [ij]
  rw [← sum_erase_add _ _ uj,← sum_erase_add _ _ ui]
  have sw : ((univ.erase j).erase i : Finset α) = outside i j := by ext k; simp [outside,and_comm]
  rw [sw,P.w_symm j i]
  exact congrArg (· + P.w i j) (sub_eq_zero.mp hh)

theorem Palette.row_steps (P : Palette α) (hn : 9 ≤ Fintype.card α) {i j k : α}
    (ij : i≠j) (ki : k≠i) (kj : k≠j) :
    P.w i k-P.w j k=0 ∨ P.w i k-P.w j k=P.p ∨ P.w i k-P.w j k= -P.p := by
  let d := fun v => P.w i v-P.w j v
  obtain ⟨a,ha,b,hb,ab,bal,he⟩ := P.row hn i j ij
  have sz := outside_card i j ij
  let t := ((outside i j).erase a).erase b
  have countT : t.card+2=(outside i j).card := by
    have hb' : b∈(outside i j).erase a := mem_erase.mpr ⟨Ne.symm ab,hb⟩
    have h1 := card_erase_add_one hb'
    have h2 := card_erase_add_one ha
    dsimp [t]; omega
  obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp (by omega : 1<t.card)
  simp only [t,mem_erase,mem_outside] at hx hy
  let s := ({a,x,y} : Finset α)
  have ain := mem_outside.mp ha
  have sub : s ⊆ outside i j := by
    simp only [s,insert_subset_iff,singleton_subset_iff]
    exact ⟨ha,mem_outside.mpr hx.2.2,mem_outside.mpr hy.2.2⟩
  have ni : i∉s := fun hit => (mem_outside.mp (sub hit)).2 rfl
  have nj : j∉s := fun hit => (mem_outside.mp (sub hit)).1 rfl
  have szs : s.card=3 := card_triple_eq_three_iff.mpr ⟨Ne.symm hx.2.1,Ne.symm hy.2.1,xy⟩
  have hh := P.diff_score szs ni nj
  rw [sum_pair_support _ _ sub _ ab he,if_pos (show a∈s by simp [s]),if_neg (show b∉s by simp [s,Ne.symm ab,Ne.symm hx.1,Ne.symm hy.1]),add_zero] at hh
  have gap := P.equal_gaps hn
  have options (z z' : Fin 3) (h : ¬ (z=0 ∧ z'=2) ∧ ¬ (z=2 ∧ z'=0)) :
      levelValue P.p P.q z-levelValue P.p P.q z'=0 ∨ levelValue P.p P.q z-levelValue P.p P.q z'=P.p ∨ levelValue P.p P.q z-levelValue P.p P.q z'= -P.p := by
    fin_cases z <;> fin_cases z' <;>
      first | exact False.elim (h.1 ⟨rfl,rfl⟩) | exact False.elim (h.2 ⟨rfl,rfl⟩) |
        norm_num [levelValue,gap] <;> first | left; ring | right; left; ring | right; right; ring
  have poss := options _ _ (P.edge s i j szs ni nj)
  unfold difference at hh
  rw [hh] at poss
  by_cases ka : k=a
  · simpa [ka] using poss
  by_cases kb : k=b
  · subst k
    rcases poss with z | z | z
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  exact Or.inl (he k (mem_outside.mpr ⟨kj,ki⟩) ka kb)

end X1Johnson

namespace X1Johnson
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem Palette.binary_weights (P : Palette α) (hn : 9 ≤ Fintype.card α) :
    ∃ m : ℚ, ∀ i j : α, i≠j → P.w i j=m ∨ P.w i j=m+P.p := by
  classical
  let E : Finset (α×α) := univ.filter (fun z => z.1≠z.2)
  obtain ⟨a,_,b,_,ab⟩ := one_lt_card.mp (show 1<(univ : Finset α).card by simpa using (show 1<Fintype.card α by omega))
  have nE : E.Nonempty := ⟨(a,b),by simp [E,ab]⟩
  obtain ⟨⟨u,v⟩,hu,least⟩ := exists_min_image E (fun z => P.w z.1 z.2) nE
  have uv : u≠v := by simpa [E] using hu
  let m := P.w u v
  refine ⟨m,?_⟩
  have low (i j : α) (ij : i≠j) : m≤P.w i j := least (i,j) (by simp [E,ij])
  have step (i j t : α) (ij : i≠j) (it : i≠t) :
      P.w i j-P.w i t=0 ∨ P.w i j-P.w i t=P.p ∨ P.w i j-P.w i t= -P.p := by
    by_cases jt : j=t
    · simp [jt]
    simpa only [P.w_symm j i,P.w_symm t i] using P.row_steps hn jt ij it
  have binU (j : α) (uj : u≠j) : P.w u j=m ∨ P.w u j=m+P.p := by
    have ls := low u j uj
    have e := step u j v uj uv
    change P.w u j-m=0 ∨ P.w u j-m=P.p ∨ P.w u j-m= -P.p at e
    rcases e with e | e | e
    · left; linarith
    · right; linarith
    · have := P.hp; linarith
  have strict : (∑ k ∈ univ.erase u, P.w u k) < (Fintype.card α-1 : ℕ)*(m+P.p) := by
    calc
      _ < ∑ _ ∈ univ.erase u, (m+P.p) := by
        apply sum_lt_sum
        · intro k hk
          rcases binU k (Ne.symm (mem_erase.mp hk).1) with h|h <;> linarith [P.hp]
        · exact ⟨v,by simp [Ne.symm uv],by change m < m + P.p; linarith [P.hp]⟩
      _ = _ := by simp; ring
  intro i j ij
  by_cases ui : u=i
  · subst i; exact binU j ij
  have wiu := binU i ui
  rw [P.w_symm u i] at wiu
  have exists_low : ∃ t ∈ univ.erase i, P.w i t < m+P.p := by
    by_contra! none
    have hh : (∑ _ ∈ univ.erase i, (m+P.p)) ≤ ∑ t ∈ univ.erase i, P.w i t := sum_le_sum none
    rw [← P.row_regular hn u i] at hh
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ] at hh
    linarith
  obtain ⟨t,ht,lt⟩ := exists_low
  have it := Ne.symm (mem_erase.mp ht).1
  have eq : P.w i t=m := by
    have e := step i t u it (Ne.symm ui)
    have l := low i t it
    rcases wiu with z|z <;> rcases e with e|e|e <;> linarith [P.hp]
  have e := step i j t ij it
  have l := low i j ij
  rw [eq] at e
  rcases e with e|e|e
  · left; linarith
  · right; linarith
  · linarith [P.hp]

def highNeighbors (P : Palette α) (m : ℚ) (i : α) := (univ.erase i).filter (fun j => P.w i j=m+P.p)

@[simp] theorem mem_high (P : Palette α) (m : ℚ) (i j : α) :
    j∈highNeighbors P m i ↔ j≠i ∧ P.w i j=m+P.p := by simp [highNeighbors]

theorem unique_gain (P : Palette α) (hn : 9≤Fintype.card α) {i j : α} (ij : i≠j) {u v : α}
    (hu : u∈outside i j) (hv : v∈outside i j)
    (pu : 0<P.w i u-P.w j u) (pv : 0<P.w i v-P.w j v) : u=v := by
  obtain ⟨a,ha,b,hb,ab,bal,he⟩ := P.row hn i j ij
  have hit (k : α) (hk : k∈outside i j) (pos : 0<P.w i k-P.w j k) : k=a ∨ k=b := by
    by_contra! h
    rw [he k hk h.1 h.2] at pos
    exact (lt_irrefl _ pos)
  rcases hit _ hu pu with rfl|rfl <;> rcases hit _ hv pv with rfl|rfl <;> first | rfl | linarith

structure RegularGround (α : Type*) [Fintype α] [DecidableEq α] where
  N : α → Finset α
  k : ℕ
  reg : ∀ i, (N i).card=k
  loopless : ∀ i, i∉N i
  symm : ∀ i j, j∈N i ↔ i∈N j
  bound : ∀ i j, i≠j → ((N i).filter (fun u => u≠j ∧ u∉N j)).card≤1

theorem Palette.ground (P : Palette α) (hn : 9≤Fintype.card α) :
    ∃ (G : RegularGround α) (m : ℚ), ∀ i j : α, i≠j → P.w i j=m+(if j∈G.N i then P.p else 0) := by
  obtain ⟨m,bin⟩ := P.binary_weights hn
  let N := highNeighbors P m
  have weight (i j : α) (ij : i≠j) : P.w i j=m+(if j∈N i then P.p else 0) := by
    rcases bin i j ij with z|z
    · have hp := P.hp
      simp [N,z,Ne.symm ij,ne_of_lt hp,show m≠m+P.p by linarith]
    · simp [N,z,Ne.symm ij]
  have total (i : α) : (∑ j ∈ univ.erase i, P.w i j) = (Fintype.card α-1:ℕ)*m+(N i).card*P.p := by
    calc
      _ = ∑ j ∈ univ.erase i, (m+(if j ∈ N i then P.p else 0)) :=
        sum_congr rfl (fun j hj => weight i j (Ne.symm (mem_erase.mp hj).1))
      _ = _ := by
        rw [sum_add_distrib,← sum_filter]
        have hh : (univ.erase i).filter (· ∈ N i) = N i := by ext j; simp [N]
        rw [hh]; simp
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0<(univ : Finset α).card by simp; omega)
  let k := (N r).card
  have reg (i : α) : (N i).card=k := by
    have eq := P.row_regular hn i r
    rw [total,total] at eq
    have hmul : ((N i).card:ℚ)*P.p=((N r).card:ℚ)*P.p := by linarith
    exact_mod_cast mul_right_cancel₀ (ne_of_gt P.hp) hmul
  have loopless (i : α) : i∉N i := by simp [N]
  have symm (i j : α) : j∈N i ↔ i∈N j := by simp [N,P.w_symm i j,ne_comm]
  have bound (i j : α) (ij : i≠j) : ((N i).filter (fun u => u≠j ∧ u∉N j)).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    have inc (y : α) (hy : y∈(N i).filter (fun u => u≠j ∧ u∉N j)) : y∈outside i j ∧ 0<P.w i y-P.w j y := by
      obtain ⟨yi,yj,low⟩ := mem_filter.mp hy
      have ne := (mem_high P m i y).mp yi
      refine ⟨mem_outside.mpr ⟨yj,ne.1⟩,?_⟩
      rw [weight i y (Ne.symm ne.1),weight j y (Ne.symm yj),if_pos yi,if_neg low]
      linarith [P.hp]
    exact unique_gain P hn ij (inc u hu).1 (inc v hv).1 (inc u hu).2 (inc v hv).2
  exact ⟨⟨N,k,reg,loopless,symm,bound⟩,m,weight⟩

end X1Johnson

namespace X1Johnson
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem RegularGround.degree_cases (G : RegularGround α) (hn : 9≤Fintype.card α) :
    G.k=0 ∨ G.k=1 ∨ G.k+2=Fintype.card α ∨ G.k+1=Fintype.card α := by
  classical
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<(univ : Finset α).card by simp; omega)
  let U : Finset α := univ.erase i
  have sz : U.card+1=Fintype.card α := by simpa [U] using card_erase_add_one (mem_univ i)
  have avoid (u : α) (hu : u∈G.N i) : U.filter (fun w => u≠w ∧ u∉G.N w) = (univ.erase u) \ G.N u := by
    have ih : i∈G.N u := (G.symm i u).mp hu
    ext w
    simp only [U,mem_filter,mem_erase,mem_univ,true_and,and_true,mem_sdiff,G.symm w u]
    grind
  have countU (u : α) (hu : u∈G.N i) :
      (∑ w ∈ U, if u≠w ∧ u∉G.N w then 1 else 0) = Fintype.card α-1-G.k := by
    rw [← sum_filter,avoid u hu]
    have sub : G.N u ⊆ univ.erase u := by
      intro w hw
      exact mem_erase.mpr ⟨fun eq => G.loopless u (eq ▸ hw),mem_univ _⟩
    simp [card_sdiff_of_subset sub,G.reg u]
  have total : G.k*(Fintype.card α-1-G.k) ≤ Fintype.card α-1 := by
    calc
      _ = ∑ u ∈ G.N i, (Fintype.card α-1-G.k) := by simp [G.reg i]
      _ = ∑ u ∈ G.N i, ∑ w ∈ U, if u≠w ∧ u∉G.N w then 1 else 0 := sum_congr rfl (fun u hu => (countU u hu).symm)
      _ = ∑ w ∈ U, ∑ u ∈ G.N i, if u≠w ∧ u∉G.N w then 1 else 0 := sum_comm
      _ ≤ ∑ _ ∈ U, 1 := by
        apply sum_le_sum
        intro w hw
        rw [← sum_filter]
        simpa using G.bound i w (Ne.symm (mem_erase.mp hw).1)
      _ = _ := by simp [U]
  have sk : G.k≤Fintype.card α-1 := by
    rw [← G.reg i]
    calc
      _ ≤ U.card := card_le_card (fun k hk => mem_erase.mpr ⟨by intro eq; subst k; exact G.loopless i hk,mem_univ _⟩)
      _ = _ := by omega
  by_contra! bad
  have k2 : 2≤G.k := by omega
  have l2 : 2≤Fintype.card α-1-G.k := by omega
  have join : G.k+(Fintype.card α-1-G.k)=Fintype.card α-1 := by omega
  have pos : 0 ≤ ((G.k:ℤ)-2)*(((Fintype.card α-1-G.k:ℕ):ℤ)-2) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast k2)) (sub_nonneg.mpr (by exact_mod_cast l2))
  have t : (G.k:ℤ)*((Fintype.card α-1-G.k:ℕ):ℤ) ≤ ((Fintype.card α-1:ℕ):ℤ) := by exact_mod_cast total
  have jj : (G.k:ℤ)+((Fintype.card α-1-G.k:ℕ):ℤ) = ((Fintype.card α-1:ℕ):ℤ) := by exact_mod_cast join
  have hh : (8:ℤ)≤((Fintype.card α-1:ℕ):ℤ) := by exact_mod_cast (show 8≤Fintype.card α-1 by omega)
  linarith only [pos,t,jj,hh]

def RegularGround.comp (G : RegularGround α) (i : α) : Finset α := (univ.erase i) \ G.N i

@[simp] theorem RegularGround.mem_comp (G : RegularGround α) {i j : α} : j∈G.comp i ↔ j≠i ∧ j∉G.N i := by simp [RegularGround.comp]

theorem RegularGround.comp_card (G : RegularGround α) (i : α) : (G.comp i).card=Fintype.card α-1-G.k := by
  have sub : G.N i ⊆ univ.erase i := fun j hj => mem_erase.mpr ⟨fun eq => G.loopless i (eq ▸ hj),mem_univ _⟩
  simp [RegularGround.comp,card_sdiff_of_subset sub,G.reg i]

theorem Palette.nonconstant (P : Palette α) (hn : 9≤Fintype.card α) :
    ¬ ∃ m : ℚ, ∀ i j : α, i≠j → P.w i j=m := by
  rintro ⟨m,same⟩
  have zinj : Function.Injective (levelValue P.p P.q) := by
    have v01 : levelValue P.p P.q 0 ≠ levelValue P.p P.q 1 := by
      change P.p+P.q≠P.p
      intro eq
      exact P.hq (by linarith)
    have v02 : levelValue P.p P.q 0 ≠ levelValue P.p P.q 2 := P.hu
    have v12 : levelValue P.p P.q 1 ≠ levelValue P.p P.q 2 := ne_of_gt P.hp
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (v01 h).elim
    · exact (v02 h).elim
    · exact (v01 h.symm).elim
    · rfl
    · exact (v12 h).elim
    · exact (v02 h.symm).elim
    · exact (v12 h.symm).elim
    · rfl
  apply P.mixed 0 (Or.inl rfl)
  intro i j s hs ni nj
  have sc := P.diff_score hs ni nj
  have zero : (∑ a ∈ s, (P.w i a-P.w j a))=0 := by
    apply sum_eq_zero
    intro a ha
    have ia : i≠a := by intro z; exact ni (z.symm ▸ ha)
    have ja : j≠a := by intro z; exact nj (z.symm ▸ ha)
    rw [same i a ia,same j a ja,sub_self]
  exact congrArg (fun z => indicator z 0) (zinj (sub_eq_zero.mp (sc.trans zero)))

structure Mate (α : Type*) where
  partner : α → α
  invert : ∀ i, partner (partner i)=i
  diff : ∀ i, partner i≠i

theorem mate_of_neighbors (N : α → Finset α) (one : ∀ i, (N i).card=1) (nl : ∀ i, i∉N i)
    (sym : ∀ i j, j∈N i ↔ i∈N j) : ∃ A : Mate α, ∀ i j, j∈N i ↔ j=A.partner i := by
  classical
  choose p hp using fun i => card_eq_one.mp (one i)
  have iff (i j : α) : j∈N i ↔ j=p i := by rw [hp]; simp
  have inv (i : α) : p (p i)=i := ((iff _ _).mp ((sym i (p i)).mp ((iff _ _).mpr rfl))).symm
  have nf (i : α) : p i≠i := fun h => nl i ((iff i i).mpr h.symm)
  exact ⟨⟨p,inv,nf⟩,iff⟩

theorem Palette.matching (P : Palette α) (hn : 9≤Fintype.card α) :
    ∃ (A : Mate α) (m δ : ℚ), δ≠0 ∧ ∀ i j : α, i≠j → P.w i j=m+(if j=A.partner i then δ else 0) := by
  obtain ⟨G,m,W⟩ := P.ground hn
  rcases G.degree_cases hn with k0 | k1 | l1 | l0
  · exfalso
    apply P.nonconstant hn
    refine ⟨m,fun i j ij => ?_⟩
    have emp := card_eq_zero.mp ((G.reg i).trans k0)
    simp [W i j ij,emp]
  · obtain ⟨A,hA⟩ := mate_of_neighbors G.N (fun i => (G.reg i).trans k1) G.loopless G.symm
    exact ⟨A,m,P.p,ne_of_gt P.hp,fun i j ij => by simpa only [← hA i j] using W i j ij⟩
  · have cm (i : α) : (G.comp i).card=1 := by rw [G.comp_card]; omega
    obtain ⟨A,hA⟩ := mate_of_neighbors G.comp cm (by simp) (fun i j => by simp [G.symm i j,ne_comm])
    refine ⟨A,m+P.p,-P.p,neg_ne_zero.mpr (ne_of_gt P.hp),?_⟩
    intro i j ij
    have eq : j∉G.N i ↔ j=A.partner i := by
      constructor
      · intro nm
        exact (hA i j).mp (G.mem_comp.mpr ⟨Ne.symm ij,nm⟩)
      · intro yes
        exact (G.mem_comp.mp ((hA i j).mpr yes)).2
    rw [W i j ij]
    by_cases h : j∈G.N i
    · rw [if_pos h,if_neg (fun z => eq.mpr z h),add_zero]
    · rw [if_neg h,if_pos (eq.mp h)]
      ring
  · exfalso
    apply P.nonconstant hn
    refine ⟨m+P.p,fun i j ij => ?_⟩
    have emp : G.comp i=∅ := card_eq_zero.mp (by rw [G.comp_card]; omega)
    have mem : j∈G.N i := by
      by_contra nm
      have : j∈G.comp i := G.mem_comp.mpr ⟨Ne.symm ij,nm⟩
      simp [emp] at this
    simp [W i j ij,mem]

end X1Johnson

namespace X1Johnson
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

def alt4 (g : Bool→Bool→Bool→Bool→ℚ) : ℚ := alt3 (g false)-alt3 (g true)

theorem Palette.cube_zero (P : Palette α) (a b c d : Bool→α)
    (fresh : ∀ i j k l, [a i,b j,c k,d l].Nodup) (z : Fin 3→ℚ) :
    alt4 (fun i j k l => z (P.L {a i,b j,c k,d l}))=0 := by
  obtain ⟨H,hH⟩ := P.triples z
  have eqn (i j k l : Bool) : z (P.L {a i,b j,c k,d l})=
      H {a i,b j,c k}+H {a i,b j,d l}+H {a i,c k,d l}+H {b j,c k,d l} := by
    have h := fresh i j k l
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,or_false,not_or,and_true] at h
    rw [hH, pick_triple_values]
    all_goals simp_all
  unfold alt4 alt3
  simp only [eqn]
  ring

theorem Mate.injective (A : Mate α) : Function.Injective A.partner := fun _ _ h => by
  simpa only [A.invert] using congrArg A.partner h

theorem Mate.four [LinearOrder α] (A : Mate α) (hn : 8≤Fintype.card α) :
    ∃ f : Fin 4 → α, Function.Injective f ∧ ∀ i j, f i ≠ A.partner (f j) := by
  classical
  let R := univ.filter (fun i => i<A.partner i)
  have inside (i : α) : i∈R ↔ i<A.partner i := by simp [R]
  have cover : (univ : Finset α) ⊆ R∪R.image A.partner := by
    intro i _
    by_cases hi : i<A.partner i
    · exact mem_union_left _ ((inside i).mpr hi)
    · have hlt : A.partner i < i := lt_of_le_of_ne (le_of_not_gt hi) (A.diff i)
      exact mem_union_right _ (mem_image.mpr ⟨A.partner i,(inside _).mpr (by simpa only [A.invert] using hlt),A.invert i⟩)
  have card := card_le_card cover
  have bound := card_union_le R (R.image A.partner)
  have bound' := card_image_le (s:=R) (f:=A.partner)
  rw [card_univ] at card
  have small : Fintype.card (Fin 4)≤Fintype.card R := by simp; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le small
  refine ⟨fun i => (e i).1,fun i j h => e.injective (Subtype.ext h),?_⟩
  intro i j h
  have hi := (inside _).mp (e i).2
  have hj := (inside _).mp (e j).2
  change (e i).val=A.partner (e j).val at h
  rw [h,A.invert] at hi
  exact (lt_asymm hi hj)

theorem Palette.impossible [LinearOrder α] (P : Palette α) (hn : 9≤Fintype.card α) : False := by
  obtain ⟨A,m,δ,nonzero,weight⟩ := P.matching hn
  obtain ⟨f,inj,disj⟩ := A.four (by omega)
  let left : Bool → Fin 4 := fun i => if i then 1 else 0
  let right : Bool → Fin 4 := fun i => if i then 3 else 2
  let x := fun i => f (left i)
  let y := fun i => f (right i)
  have lx : Function.Injective left := by intro a b; cases a <;> cases b <;> decide
  have ly : Function.Injective right := by intro a b; cases a <;> cases b <;> decide
  have lr (i j : Bool) : left i ≠ right j := by cases i <;> cases j <;> decide
  have xx : Function.Injective x := inj.comp lx
  have yy : Function.Injective y := inj.comp ly
  have sep (i j : Bool) : x i ≠ y j := fun h => lr _ _ (inj h)
  have xmx (i j : Bool) : x i ≠ A.partner (x j) := disj _ _
  have xmy (i j : Bool) : x i ≠ A.partner (y j) := disj _ _
  have ymx (i j : Bool) : y i ≠ A.partner (x j) := disj _ _
  have ymy (i j : Bool) : y i ≠ A.partner (y j) := disj _ _
  have mm (i j : Bool) : A.partner (x i) ≠ A.partner (y j) := fun h => sep _ _ (A.injective h)
  have fresh (i j k l : Bool) : [x i,A.partner (x j),y k,A.partner (y l)].Nodup := by
    simp [xmx i j,sep i k,xmy i l,Ne.symm (ymx k j),mm j l,ymy k l]
  have score (i j k l : Bool) : levelValue P.p P.q (P.L {x i,A.partner (x j),y k,A.partner (y l)})=
      6*m+(if i=j then δ else 0)+(if k=l then δ else 0) := by
    have card : ({x i,A.partner (x j),y k,A.partner (y l)} : Finset α).card=4 := by
      simp [xmx i j,sep i k,xmy i l,Ne.symm (ymx k j),mm j l,ymy k l]
    rw [P.pairs _ card, pick_pair_values _ _ _ _ _ (xmx i j) (sep i k) (xmy i l) (Ne.symm (ymx k j)) (mm j l) (ymy k l)]
    change P.w _ _+P.w _ _+P.w _ _+P.w _ _+P.w _ _+P.w _ _=_
    rw [weight _ _ (xmx i j),weight _ _ (sep i k),weight _ _ (xmy i l),weight _ _ (Ne.symm (ymx k j)),
      weight _ _ (mm j l),weight _ _ (ymy k l)]
    simp only [A.injective.eq_iff,xx.eq_iff,yy.eq_iff,ymx,Ne.symm (sep i l),Ne.symm (sep j k),
      A.invert,Ne.symm (xmy j l),if_false]
    have mirror (a b : Bool) : (if a=b then δ else 0)=(if b=a then δ else 0) := by
      by_cases h : a=b
      · simp [h]
      · simp [h,Ne.symm h]
    rw [mirror j i,mirror l k]
    ring
  have zero := P.cube_zero x (fun j => A.partner (x j)) y (fun l => A.partner (y l)) fresh (fun z => (levelValue P.p P.q z)^2)
  simp only [alt4,alt3,score,Bool.false_eq_true,Bool.true_eq_false,if_false,if_true] at zero
  have contra : 8*δ^2=0 := by linear_combination zero
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 nonzero)) contra

end X1Johnson

namespace X1Johnson
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

def layerSets (k : ℕ) : Finset (Finset α) := univ.powersetCard k

@[simp] theorem mem_layerSets {s : Finset α} {k : ℕ} : s ∈ layerSets k ↔ s.card=k := by
  simp [layerSets]

def neighbor (s t : Finset α) : Prop := (s∩t).card=3

def nbrs (s : Finset α) : Finset (Finset α) := (layerSets 4).filter (fun t => (s∩t).card=3)

@[simp] theorem mem_nbrs {s t : Finset α} : t ∈ nbrs s ↔ t.card=4 ∧ (s∩t).card=3 := by simp [nbrs]

def adjacency (f : Finset α → ℚ) (s : Finset α) : ℚ := ∑ t ∈ nbrs s, f t

theorem sub_layer_sum (k : ℕ) (h : Finset α → ℚ) (s : Finset α) :
    pickSum k h s = ∑ t ∈ layerSets k, if t ⊆ s then h t else 0 := by
  classical
  rw [← sum_filter]
  apply sum_congr _ (fun t _ => rfl)
  ext t
  simp [mem_powersetCard, and_comm]

theorem nbrs_image (s : Finset α) (hs : s.card=4) : nbrs s =
    (s ×ˢ (univ \ s)).image (fun p : α × α => insert p.2 (s.erase p.1)) := by
  classical
  ext t
  rw [mem_nbrs,mem_image]
  constructor
  · rintro ⟨ht,hi⟩
    have cs : (s \ t).card=1 := by have := card_sdiff_add_card_inter s t; omega
    have ct : (t \ s).card=1 := by have := card_sdiff_add_card_inter t s; rw [inter_comm t s] at this; omega
    obtain ⟨a,ha⟩ := card_eq_one.mp cs
    obtain ⟨b,hb⟩ := card_eq_one.mp ct
    have aiff (i : α) : (i∈s ∧ i∉t) ↔ i=a := by simpa only [mem_sdiff,mem_singleton] using (congrArg (fun z : Finset α => i∈z) ha).to_iff
    have biff (i : α) : (i∈t ∧ i∉s) ↔ i=b := by simpa only [mem_sdiff,mem_singleton] using (congrArg (fun z : Finset α => i∈z) hb).to_iff
    have hsa := (aiff a).2 rfl
    have hsb := (biff b).2 rfl
    refine ⟨(a,b),by simp [hsa.1,hsb.2],?_⟩
    ext i
    simp only [mem_insert,mem_erase]
    have h1 := aiff i
    have h2 := biff i
    grind
  · rintro ⟨⟨a,b⟩,hp,rfl⟩
    obtain ⟨ha,hb⟩ : a∈s ∧ b∉s := by simpa using hp
    have hn : b ∉ s.erase a := fun h => hb (mem_of_mem_erase h)
    have eq : s∩insert b (s.erase a) = s.erase a := by ext i; simp; grind
    rw [eq,card_insert_of_notMem hn,card_erase_of_mem ha,hs]
    decide

theorem swap_image_inj (s : Finset α) : Set.InjOn (fun p : α × α => insert p.2 (s.erase p.1))
    ↑(s ×ˢ (univ \ s)) := by
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
  obtain ⟨ha,hb⟩ : a∈s ∧ b∉s := by simpa using hp
  obtain ⟨hc,hd⟩ : c∈s ∧ d∉s := by simpa using hq
  change insert b (s.erase a) = insert d (s.erase c) at he
  have hbd : b=d := by
    have hit : b ∈ insert d (s.erase c) := he ▸ mem_insert_self _ _
    simp [hb] at hit
    exact hit
  have hac : a=c := by
    by_contra hh
    have hit : a ∈ insert b (s.erase a) := he.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hh,ha⟩)
    simp at hit
    exact hb (hit ▸ ha)
  simp [hac,hbd]

theorem adjacency_swaps (f : Finset α → ℚ) (s : Finset α) (hs : s.card=4) : adjacency f s =
    ∑ a ∈ s, ∑ b ∈ univ \ s, f (insert b (s.erase a)) := by
  unfold adjacency
  rw [nbrs_image s hs, sum_image (swap_image_inj s), sum_product]

theorem neighbor_count (s : Finset α) (hs : s.card=4) : (nbrs s).card=4*(Fintype.card α-4) := by
  rw [nbrs_image s hs,card_image_of_injOn (swap_image_inj s),card_product,card_sdiff_of_subset (subset_univ _),card_univ,hs]

theorem subset_swap {Y X : Finset α} {a b : α} (ha : a∈X) (hb : b∉X) :
    Y ⊆ insert b (X.erase a) ↔ a∉Y ∧ Y\X ⊆ {b} := by
  constructor
  · intro H
    refine ⟨?_,?_⟩
    · intro h
      have := H h
      simp at this
      exact hb (this ▸ ha)
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
      simpa [h2] using H h1
  · rintro ⟨hn,hw⟩ i hi
    by_cases hx : i∈X
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hn (e ▸ hi),hx⟩)
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hw (mem_sdiff.mpr ⟨hi,hx⟩))))

theorem containment_count (Y X : Finset α) (hX : X.card=4) :
    adjacency (fun Z => if Y ⊆ Z then 1 else 0) X =
      ((X\Y).card : ℚ) *
      (if (Y\X).card=0 then (Fintype.card α-4 : ℕ) else if (Y\X).card=1 then 1 else 0 : ℚ) := by
  classical
  let out := univ \ X
  have inside : (∑ a ∈ X, (if a∉Y then (1:ℚ) else 0)) = (X\Y).card := by
    rw [← Finset.sum_filter]
    simp [Finset.sdiff_eq_filter]
  have countOutside : (∑ b ∈ out, (if Y\X ⊆ {b} then (1:ℚ) else 0)) =
      (if (Y\X).card=0 then (Fintype.card α-4 : ℕ) else if (Y\X).card=1 then 1 else 0 : ℚ) := by
    by_cases h0 : (Y\X).card=0
    · have emp := card_eq_zero.mp h0
      simp [emp,out,card_sdiff_of_subset (subset_univ X),hX]
    by_cases h1 : (Y\X).card=1
    · obtain ⟨b,he⟩ := card_eq_one.mp h1
      have hb : b∈out := by
        have : b∈Y\X := by rw [he]; simp
        simp [out,(mem_sdiff.mp this).2]
      simp [he,hb,eq_comm]
    · have bad (b : α) : ¬ Y\X ⊆ {b} := by
        intro H
        have hh := card_le_card H
        simp only [card_singleton] at hh
        omega
      simp [h0,h1,bad]
  rw [adjacency_swaps _ _ hX,← inside,← countOutside,sum_mul]
  apply sum_congr rfl
  intro a ha
  by_cases h : a∈Y
  · have fail (b : α) (hb : b ∈ univ\X) : ¬ Y ⊆ insert b (X.erase a) :=
      fun H => ((subset_swap ha (mem_sdiff.mp hb).2).mp H).1 h
    simp only [h,not_true_eq_false,if_false,zero_mul]
    exact sum_eq_zero (fun b hb => if_neg (fail b hb))
  · simp only [h,not_false_eq_true,if_true,one_mul]
    apply sum_congr rfl
    intro b hb
    simp only [subset_swap ha (mem_sdiff.mp hb).2,h,not_false_eq_true,true_and]

end X1Johnson

namespace X1Johnson
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

def through (k : ℕ) (f : Finset α → ℚ) (Y : Finset α) : ℚ :=
  ∑ Z ∈ layerSets k, if Y ⊆ Z then f Z else 0

theorem inside_both (s t : Finset α) (k : ℕ) : (s.powersetCard k).filter (· ⊆ t) = (s∩t).powersetCard k := by
  ext X
  simp only [mem_filter,mem_powersetCard,subset_inter_iff]
  tauto

theorem pick_through (k l : ℕ) (f : Finset α → ℚ) (X : Finset α) :
    pickSum k (through l f) X = ∑ Z ∈ layerSets l, ((X∩Z).card.choose k : ℚ)*f Z := by
  unfold pickSum through
  rw [sum_comm]
  apply sum_congr rfl
  intro Z hZ
  rw [← sum_filter,inside_both]
  simp [card_powersetCard]

theorem adj_layer_sum (f : Finset α → ℚ) (X : Finset α) :
    adjacency f X = ∑ Z ∈ layerSets 4, if (X∩Z).card=3 then f Z else 0 := by
  unfold adjacency nbrs
  rw [sum_filter]

theorem intersection_full {X Z : Finset α} (hX : X.card=4) (hZ : Z.card=4) :
    (X∩Z).card=4 ↔ X=Z := by
  constructor
  · intro h
    have xx : X∩Z=X := eq_of_subset_of_card_le inter_subset_left (by omega)
    have zz : X∩Z=Z := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact xx.symm.trans zz
  · rintro rfl; simpa using hX

theorem pick_through_four (f : Finset α → ℚ) (X : Finset α) (hX : X.card=4) :
    pickSum 3 (through 4 f) X = adjacency f X+4*f X := by
  rw [pick_through,adj_layer_sum]
  have hx : X ∈ layerSets 4 := mem_layerSets.mpr hX
  have diag : (∑ Z ∈ layerSets 4, if Z=X then 4*f X else 0) = 4*f X := by simp [hx]
  rw [← diag,← sum_add_distrib]
  apply sum_congr rfl
  intro Z hZ
  have hh := intersection_full hX (mem_layerSets.mp hZ)
  by_cases ez : Z=X
  · subst Z; simp [hX]
  have high := card_le_card (inter_subset_left (s₂ := Z) : X∩Z⊆X)
  have ne4 : (X∩Z).card≠4 := fun e => ez (hh.mp e).symm
  have lt : (X∩Z).card≤3 := by omega
  by_cases e : (X∩Z).card=3
  · simp [ez,e]
  · have lo := Nat.choose_eq_zero_of_lt (show (X∩Z).card<3 by omega)
    simp [ez,e,lo]

theorem adj_pick (k : ℕ) (H : Finset α → ℚ) (X : Finset α) :
    adjacency (pickSum k H) X = ∑ Y ∈ layerSets k, adjacency (fun Z => if Y ⊆ Z then 1 else 0) X * H Y := by
  unfold adjacency
  simp_rw [sub_layer_sum k H]
  rw [sum_comm]
  apply sum_congr rfl
  intro Y _
  rw [sum_mul]
  apply sum_congr rfl
  intro Z _
  by_cases h : Y ⊆ Z <;> simp [h]

theorem triples_to_pairs (H : Finset α → ℚ) (X : Finset α) (hX : X.card=4) (hn : 4≤Fintype.card α) :
    adjacency (pickSum 3 H) X - ((Fintype.card α:ℚ)-10)*pickSum 3 H X =
      pickSum 2 (fun U => 2*through 3 H U) X := by
  have scale : pickSum 2 (fun U => 2*through 3 H U) X = 2*pickSum 2 (through 3 H) X := by
    unfold pickSum; rw [mul_sum]
  rw [scale,pick_through,adj_pick,sub_layer_sum,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro Y hY
  have cy := mem_layerSets.mp hY
  have h1 := card_sdiff_add_card_inter X Y
  have h2 := card_sdiff_add_card_inter Y X
  rw [inter_comm Y X] at h2
  have sub : Y ⊆ X ↔ (X∩Y).card=3 := by
    rw [← sdiff_eq_empty_iff_subset,← card_eq_zero]; omega
  have hcap : (X∩Y).card≤3 := by omega
  rw [containment_count Y X hX]
  simp only [sub]
  generalize hh : (X∩Y).card = j at *
  have cx : (X\Y).card=4-j := by omega
  have yy : (Y\X).card=3-j := by omega
  rw [cx,yy]
  interval_cases j <;> norm_num [Nat.choose,Nat.cast_sub hn] <;> ring

end X1Johnson

namespace X1Johnson
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

def pointMass (i : α) (f : Finset α → ℚ) : ℚ := ∑ X ∈ layerSets 4, if i∈X then f X else 0

theorem adj_self (f h : Finset α → ℚ) :
    (∑ X ∈ layerSets 4, h X*adjacency f X) = ∑ X ∈ layerSets 4, adjacency h X*f X := by
  simp_rw [adj_layer_sum,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro X _
  apply sum_congr rfl
  intro Y _
  rw [inter_comm Y X]
  split <;> simp_all

theorem adj_point (i : α) (X : Finset α) (hX : X.card=4) (hn : 4≤Fintype.card α) :
    adjacency (fun Z => if i∈Z then 1 else 0) X =
      if i∈X then 3*((Fintype.card α:ℚ)-4) else 4 := by
  have h := containment_count ({i} : Finset α) X hX
  simp only [singleton_subset_iff] at h
  have h1 := card_sdiff_add_card_inter X ({i} : Finset α)
  by_cases hi : i∈X
  · have sub : ({i} : Finset α) ⊆ X := singleton_subset_iff.mpr hi
    have hcx : (X\{i}).card=3 := by simpa [sdiff_singleton_eq_erase,hi,hX]
    simpa [hcx,sdiff_eq_empty_iff_subset.mpr sub,hi,Nat.cast_sub hn] using h
  · have hd : Disjoint X {i} := by simpa using hi
    rw [sdiff_eq_left.mpr hd,sdiff_eq_left.mpr hd.symm,hX] at h
    simpa [hi] using h

theorem mass_adjacency (i : α) (f : Finset α → ℚ) (hn : 4≤Fintype.card α) :
    pointMass i (adjacency f) = (3*((Fintype.card α:ℚ)-4)-4)*pointMass i f + 4*(∑ X ∈ layerSets 4, f X) := by
  let h : Finset α → ℚ := fun Z => if i∈Z then 1 else 0
  calc
    _ = ∑ X ∈ layerSets 4, h X*adjacency f X := by
      apply sum_congr rfl; intro X _; by_cases hi : i∈X <;> simp [h,hi]
    _ = _ := adj_self f h
    _ = _ := by
      unfold pointMass
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro X hx
      dsimp only [h]
      rw [adj_point i X (mem_layerSets.mp hx) hn]
      split <;> ring

theorem point_to_difference (f : Finset α → ℚ) {i j : α} (ij : i≠j) (he : pointMass i f=pointMass j f) :
    pickSum 3 (difference f i j) (outside i j) = 0 := by
  let u := outside i j
  have ni : i∉u := by simp [u]
  have nj : j∉u := by simp [u]
  have un : (univ : Finset α)=insert i (insert j u) := by ext k; simp [u]; tauto
  have hn : i∉insert j u := by simp [ij,ni]
  have mass (a : α) (H : Finset α → ℚ) (r : Finset α) (ha : a∉r) (eq : insert a r=univ) :
      pointMass a H = pickSum 3 (fun t => H (insert a t)) r := by
    change pickSum 4 (fun X => if a∈X then H X else 0) univ = _
    rw [← eq,pick_insert 3 _ _ _ ha]
    have z : pickSum 4 (fun X => if a∈X then H X else 0) r=0 := by
      apply sum_eq_zero
      intro X hx
      exact if_neg (fun hit => ha ((mem_powersetCard.mp hx).1 hit))
    simp [z]
  rw [mass i f _ hn un.symm,mass j f (insert i u) (by simp [Ne.symm ij,nj]) (by rw [insert_comm];exact un.symm),
    pick_insert 2 _ _ _ nj,pick_insert 2 _ _ _ ni] at he
  have same : pickSum 2 (fun t => f (insert i (insert j t))) u = pickSum 2 (fun t => f (insert j (insert i t))) u := by simp only [insert_comm]
  have eq := add_right_cancel (same ▸ he)
  unfold difference pickSum at *
  rw [sum_sub_distrib]; exact sub_eq_zero.mpr eq

end X1Johnson

namespace X1Johnson
open Finset Matrix Polynomial

def tri (d a b c e : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![d-a,a,0;b,d-b-c,c;0,e,d-e]

theorem scalar_entry (z : ℤ) (i j : Fin 3) : Matrix.scalar (Fin 3) z i j = if i=j then z else 0 := by
  simp only [Matrix.scalar_apply,Matrix.diagonal_apply]

theorem chain_eval (M : Matrix (Fin 3) (Fin 3) ℤ) (d l h : ℤ)
    (pol : M.charpoly=(X-C d)*(X-C (d-l))*(X-C (d-h))) (t : ℤ) :
    (Matrix.scalar _ t-M).det=(t-d)*(t-(d-l))*(t-(d-h)) := by
  rw [← Matrix.eval_charpoly,pol]
  simp

theorem chain_arithmetic (d a b c e l h : ℤ)
    (pol : (tri d a b c e).charpoly=(X-C d)*(X-C (d-l))*(X-C (d-h))) :
    a+b+c+e=l+h ∧ a*c+a*e+b*e=l*h := by
  have hp := chain_eval _ _ _ _ pol (d+1)
  have hm := chain_eval _ _ _ _ pol (d-1)
  simp only [Matrix.det_fin_three,Matrix.sub_apply,scalar_entry] at hp hm
  have t00 : tri d a b c e 0 0 = d-a := rfl
  have t01 : tri d a b c e 0 1 = a := rfl
  have t02 : tri d a b c e 0 2 = 0 := rfl
  have t10 : tri d a b c e 1 0 = b := rfl
  have t11 : tri d a b c e 1 1 = d-b-c := rfl
  have t12 : tri d a b c e 1 2 = c := rfl
  have t20 : tri d a b c e 2 0 = 0 := rfl
  have t21 : tri d a b c e 2 1 = e := rfl
  have t22 : tri d a b c e 2 2 = d-e := rfl
  norm_num [t00,t01,t02,t10,t11,t12,t20,t21,t22,
    show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,show (1:Fin 3)≠2 by decide,
    show (0:Fin 3)≠2 by decide] at hp hm
  ring_nf at hp hm ⊢
  constructor <;> linarith only [hp,hm]

theorem score_gaps (a b c e l h : ℤ) (bc : 0<b) (cc : 0<c) (lh : l<h)
    (sum : a+b+c+e=l+h) (prod : a*c+a*e+b*e=l*h) : h-a≠0 ∧ h-a-b≠0 := by
  constructor
  · intro eq
    have ha : a=h := by linarith
    subst a
    have u : b*(e-h)=0 := by linear_combination prod-h*sum
    have := (mul_eq_zero.mp u).resolve_left (ne_of_gt bc)
    linarith
  · intro eq
    have u : b*(e-l)=0 := by linear_combination prod-a*sum+(l-a)*eq
    have := (mul_eq_zero.mp u).resolve_left (ne_of_gt bc)
    linarith

theorem plus_four_surjective (M : Matrix (Fin 3) (Fin 3) ℤ) (d l h : ℤ)
    (pol : M.charpoly=(X-C d)*(X-C (d-l))*(X-C (d-h)))
    (hd : -4<d) (hl : -4<d-l) (hh : -4<d-h) (z : Fin 3→ℚ) :
    ∃ r : Fin 3→ℚ, ∀ i, (∑ j, (M i j:ℚ)*r j)+4*r i = z i := by
  let N : Matrix (Fin 3) (Fin 3) ℤ := Matrix.scalar _ (-4)-M
  have ne : N.det≠0 := by
    change (Matrix.scalar (Fin 3) (-4:ℤ)-M).det≠0
    rw [chain_eval M d l h pol (-4)]
    exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  let H : Matrix (Fin 3) (Fin 3) ℚ := N.map (Int.castRingHom ℚ)
  have inv : H.det≠0 := by
    change ((Int.castRingHom ℚ).mapMatrix N).det≠0
    rw [← RingHom.map_det]
    change (N.det:ℚ)≠0
    exact_mod_cast ne
  obtain ⟨r,hr⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (H.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr inv)) z
  refine ⟨fun j => -r j,fun i => ?_⟩
  have hw := congrFun hr i
  change ∑ j, (H i j)*r j = z i at hw
  have formula (j : Fin 3) : H i j = (if i=j then -4 else 0) - (M i j:ℚ) := by
    change (((Matrix.scalar (Fin 3) (-4:ℤ) i j - M i j : ℤ) : ℚ)) = _
    rw [scalar_entry]
    by_cases ij : i=j <;> simp [ij]
  simp_rw [formula,sub_mul] at hw
  rw [sum_sub_distrib] at hw
  have diag : (∑ j : Fin 3, (if i=j then (-4:ℚ) else 0)*r j) = -4*r i := by
    simp_rw [ite_mul,zero_mul]; simp
  rw [diag] at hw
  simp only [mul_neg,sum_neg_distrib]
  linarith

theorem impossible_eight (a b c e : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (he : 0<e)
    (as : a≤16) (bs : b+c≤16) (es : e≤16) (t : a+b+c+e=32) (k : a*c+a*e+b*e=252)
    (d0 : 252 ∣ 70*b*e) (d1 : 252 ∣ 70*a*e) : False := by
  have upper (A B C E : ℤ) (cA : A≤16) (cE : E≤16) (pB : 0<B) (pC : 0<C)
      (sum : A+B+C+E=32) (prod : A*C+A*E+B*E=252) (gt : E<A) :
      (A=15 ∨ A=16) ∧ E=12 ∧ B=1 := by
    have bmul : (A-E)*B=(A-14)*(18-A) := by linear_combination A*sum-prod
    have cmul : (E-A)*C=(E-14)*(18-E) := by linear_combination E*sum-prod
    have pos : 0<(A-E)*B := mul_pos (by omega) pB
    have neg : (E-A)*C<0 := mul_neg_of_neg_of_pos (by omega) pC
    have a14 : 14<A := by
      by_contra! bad
      have z : (A-14)*(18-A)≤0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    have e14 : E<14 := by
      by_contra! bad
      have z : 0≤(E-14)*(18-E) := mul_nonneg (by omega) (by omega)
      omega
    have ca : A=15 ∨ A=16 := by omega
    refine ⟨ca,?_⟩
    rcases ca with rfl|rfl
    · have mult : (15-E)*B=3 := by linarith
      have one : B=1 := by nlinarith [mul_nonneg (show 0≤(15-E)-2 by omega) (show 0≤B-1 by omega)]
      rw [one,mul_one] at mult
      exact ⟨by omega,one⟩
    · have mult : (16-E)*B=4 := by linarith
      have one : B=1 := by nlinarith [mul_nonneg (show 0≤(16-E)-3 by omega) (show 0≤B-1 by omega)]
      rw [one,mul_one] at mult
      exact ⟨by omega,one⟩
  zify at as bs es t k hb hc
  rcases lt_trichotomy (a:ℤ) e with ae | ae | ae
  · have alt := upper e c b a es as hc hb (by linarith) (by linear_combination k) ae
    obtain ⟨x,eq,ec⟩ := alt
    rcases x with x|x <;> have aa : a=12 := by omega
    · have ee : e=15 := by omega
      have bb : b=4 := by omega
      subst a e b; norm_num at d0
    · have ee : e=16 := by omega
      have bb : b=3 := by omega
      subst a e b; norm_num at d0
  · have eq : a=e := by omega
    subst e
    have zero : ((a:ℤ)-14)*(18-a)=0 := by linear_combination k-a*t
    rcases mul_eq_zero.mp zero with h|h
    · have a14 : a=14 := by omega
      subst a; norm_num at d1
    · omega
  · obtain ⟨_,eq,ob⟩ := upper a b c e as es hb hc t k ae
    have ee : e=12 := by omega
    have bb : b=1 := by omega
    subst e b; norm_num at d0

end X1Johnson

namespace X1Johnson
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

structure RegularPartition (α : Type*) [Fintype α] [DecidableEq α] where
  L : Finset α → Fin 3
  M : Matrix (Fin 3) (Fin 3) ℤ
  count : ∀ (X : Finset α) (j : Fin 3), X.card=4 → M (L X) j = (((nbrs X).filter (fun Y => L Y=j)).card : ℤ)
  hit : ∀ j : Fin 3, ∃ X : Finset α, X.card=4 ∧ L X=j
  edge : ∀ {X Y : Finset α}, X.card=4 → Y ∈ nbrs X → ¬ (L X=0 ∧ L Y=2) ∧ ¬ (L X=2 ∧ L Y=0)
  meets : ∀ k : Fin 3, k=0 ∨ k=2 → ∃ X Y : Finset α, X.card=4 ∧ Y∈nbrs X ∧ L X=k ∧ L Y=1
  balance0 : ∀ i j : α, pointMass i (fun X => indicator (L X) 0)=pointMass j (fun X => indicator (L X) 0)

variable (Q : RegularPartition α)

def RegularPartition.cell (j : Fin 3) := (layerSets 4).filter (fun X => Q.L X=j)

theorem RegularPartition.action (r : Fin 3→ℚ) (X : Finset α) (hX : X.card=4) :
    adjacency (fun Y => r (Q.L Y)) X = ∑ j, (Q.M (Q.L X) j:ℚ)*r j := by
  unfold adjacency
  calc
    _ = ∑ j : Fin 3, ∑ Y ∈ nbrs X, if Q.L Y=j then r j else 0 := by rw [sum_comm]; simp
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter,Q.count _ _ hX]; simp

theorem RegularPartition.row_total (j : Fin 3) : (∑ k, Q.M j k)=4*(Fintype.card α-4 : ℕ) := by
  obtain ⟨X,hX,lab⟩ := Q.hit j
  have h := Q.action (fun _ => 1) X hX
  simp [adjacency,neighbor_count X hX,lab] at h
  exact_mod_cast h.symm

theorem RegularPartition.forbid (i j : Fin 3) (hij : (i=0 ∧ j=2) ∨ (i=2 ∧ j=0)) : Q.M i j=0 := by
  obtain ⟨X,hX,lab⟩ := Q.hit i
  rw [← lab,Q.count _ _ hX]
  apply Int.natCast_eq_zero.mpr
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro Y hY
  obtain ⟨hn,hy⟩ := mem_filter.mp hY
  have avoid := Q.edge hX hn
  grind

theorem RegularPartition.positive (k : Fin 3) (hk : k=0 ∨ k=2) : 0<Q.M k 1 ∧ 0<Q.M 1 k := by
  obtain ⟨X,Y,hX,hY,lx,ly⟩ := Q.meets k hk
  obtain ⟨sz,hi⟩ := mem_nbrs.mp hY
  have sw : X∈nbrs Y := mem_nbrs.mpr ⟨hX,by rwa [inter_comm]⟩
  have h1 := Q.count X 1 hX
  have h2 := Q.count Y k sz
  rw [lx] at h1
  rw [ly] at h2
  rw [h1,h2]
  constructor
  · exact_mod_cast card_pos.mpr ⟨Y,mem_filter.mpr ⟨hY,ly⟩⟩
  · exact_mod_cast card_pos.mpr ⟨X,mem_filter.mpr ⟨sw,lx⟩⟩

theorem RegularPartition.tridiagonal (hn : 4≤Fintype.card α) :
    ∃ a b c e : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<e ∧
    Q.M=tri (4*((Fintype.card α:ℤ)-4)) a b c e := by
  obtain ⟨pa,pb⟩ := Q.positive 0 (Or.inl rfl)
  obtain ⟨pe,pc⟩ := Q.positive 2 (Or.inr rfl)
  have z0 := Q.forbid 0 2 (Or.inl ⟨rfl,rfl⟩)
  have z2 := Q.forbid 2 0 (Or.inr ⟨rfl,rfl⟩)
  have t0 := Q.row_total 0
  have t1 := Q.row_total 1
  have t2 := Q.row_total 2
  rw [Fin.sum_univ_three] at t0 t1 t2
  push_cast [Nat.cast_sub hn] at t0 t1 t2
  refine ⟨(Q.M 0 1).toNat,(Q.M 1 0).toNat,(Q.M 1 2).toNat,(Q.M 2 1).toNat,
    by omega,by omega,by omega,by omega,?_⟩
  rw [Int.toNat_of_nonneg pa.le,Int.toNat_of_nonneg pb.le,Int.toNat_of_nonneg pc.le,Int.toNat_of_nonneg pe.le]
  ext i j
  fin_cases i <;> fin_cases j
  · change Q.M 0 0=4*((Fintype.card α:ℤ)-4)-Q.M 0 1
    omega
  · rfl
  · exact z0
  · rfl
  · change Q.M 1 1=4*((Fintype.card α:ℤ)-4)-Q.M 1 0-Q.M 1 2
    omega
  · rfl
  · exact z2
  · rfl
  · change Q.M 2 2=4*((Fintype.card α:ℤ)-4)-Q.M 2 1
    omega

theorem RegularPartition.cell_flow (i j : Fin 3) :
    ((Q.cell i).card:ℤ)*Q.M i j=((Q.cell j).card:ℤ)*Q.M j i := by
  have grouped (i j : Fin 3) : (∑ X ∈ Q.cell i, ∑ Y ∈ Q.cell j, (if (X∩Y).card=3 then 1 else 0:ℤ)) =
      ((Q.cell i).card:ℤ)*Q.M i j := by
    calc
      _ = ∑ _ ∈ Q.cell i, Q.M i j := by
        apply sum_congr rfl
        intro X hx
        obtain ⟨hX,lab⟩ := mem_filter.mp hx
        rw [← lab,Q.count _ _ (mem_layerSets.mp hX),← sum_filter]
        have eq : (Q.cell j).filter (fun Y => (X∩Y).card=3) = (nbrs X).filter (fun Y => Q.L Y=j) := by
          ext Y; simp [RegularPartition.cell,nbrs,and_comm,and_left_comm,and_assoc]
        rw [eq]; simp
      _ = _ := by simp
  rw [← grouped,← grouped,sum_comm]
  apply sum_congr rfl
  intro X _
  apply sum_congr rfl
  intro Y _
  rw [inter_comm]

theorem RegularPartition.size_total : (Q.cell 0).card+(Q.cell 1).card+(Q.cell 2).card=(Fintype.card α).choose 4 := by
  have all : ∑ k : Fin 3, (Q.cell k).card=(layerSets 4 : Finset (Finset α)).card := by
    simp only [RegularPartition.cell,card_filter]
    rw [sum_comm]; simp
  simpa [Fin.sum_univ_three,layerSets,card_powersetCard] using all

theorem RegularPartition.not_twins (k : Fin 3) (hk : k=0 ∨ k=2) :
    ¬ ∀ i j : α, Twins (fun X => indicator (Q.L X) k) i j := by
  intro all
  obtain ⟨X,Y,hX,hY,lx,ly⟩ := Q.meets k hk
  rw [nbrs_image X hX] at hY
  obtain ⟨⟨a,b⟩,hv,rfl⟩ := mem_image.mp hY
  obtain ⟨ha,hb⟩ : a∈X ∧ b∉X := by simpa using hv
  have res := all a b (X.erase a) (by simp [ha,hX]) (notMem_erase _ _) (fun h => hb (mem_of_mem_erase h))
  change indicator (Q.L (insert a (X.erase a))) k=indicator (Q.L (insert b (X.erase a))) k at res
  change Q.L (insert b (X.erase a))=1 at ly
  rw [insert_erase ha,lx,ly] at res
  rcases hk with rfl | rfl <;> norm_num [indicator,show (1:Fin 3)≠2 by decide] at res

end X1Johnson

namespace X1Johnson
open Finset Polynomial
variable {α : Type*} [DecidableEq α] [Fintype α]

private theorem eight_counts (a b c e u v w : ℕ) (pa : 0<a) (pb : 0<b) (pc : 0<c) (pe : 0<e)
    (as : a≤16) (bs : b+c≤16) (es : e≤16) (t : a+b+c+e=32) (k : a*c+a*e+b*e=252)
    (a0 : u*a=v*b) (a1 : v*c=w*e) (total : u+v+w=70) : False := by
  apply impossible_eight a b c e pa pb pc pe as bs es t k
  · refine ⟨u,?_⟩
    zify at k a0 a1 total ⊢
    linear_combination u*k-(c+e)*a0-b*a1-b*e*total
  · refine ⟨v,?_⟩
    zify at k a0 a1 total ⊢
    linear_combination v*k+e*a0-a*a1-a*e*total

theorem RegularPartition.nonnegative (Q : RegularPartition α) (i j : Fin 3) : 0≤Q.M i j := by
  obtain ⟨X,hX,hj⟩ := Q.hit i
  rw [← hj,Q.count X j hX]
  positivity

theorem RegularPartition.no_eight (Q : RegularPartition α) (hn : Fintype.card α=8)
    (a b c e : ℕ) (pa : 0<a) (pb : 0<b) (pc : 0<c) (pe : 0<e) (form : Q.M=tri 16 a b c e)
    (t : (a:ℤ)+b+c+e=32) (k : (a:ℤ)*c+a*e+b*e=252) : False := by
  have df0 := Q.cell_flow 0 1
  have df1 := Q.cell_flow 1 2
  have nn0 := Q.nonnegative 0 0
  have nn1 := Q.nonnegative 1 1
  have nn2 := Q.nonnegative 2 2
  rw [form] at df0 df1 nn0 nn1 nn2
  change ((Q.cell 0).card:ℤ)*a=((Q.cell 1).card:ℤ)*b at df0
  change ((Q.cell 1).card:ℤ)*c=((Q.cell 2).card:ℤ)*e at df1
  change 0≤16-(a:ℤ) at nn0
  change 0≤16-(b:ℤ)-c at nn1
  change 0≤16-(e:ℤ) at nn2
  have ct := Q.size_total
  rw [hn] at ct
  apply eight_counts a b c e _ _ _ pa pb pc pe (by omega) (by omega) (by omega)
    (by exact_mod_cast t) (by exact_mod_cast k) (by exact_mod_cast df0) (by exact_mod_cast df1)
  exact ct

theorem RegularPartition.as_palette (Q : RegularPartition α) (hn : 8≤Fintype.card α)
    (d l h : ℤ) (hd : d=4*((Fintype.card α:ℤ)-4)) (hl : l=2*(Fintype.card α:ℤ)-2)
    (hh : h=3*(Fintype.card α:ℤ)-6) (pol : Q.M.charpoly=(X-C d)*(X-C (d-l))*(X-C (d-h))) :
    9≤Fintype.card α ∧ Nonempty (Palette α) := by
  have n4 : 4≤Fintype.card α := by omega
  obtain ⟨a,b,c,e,pa,pb,pc,pe,form⟩ := Q.tridiagonal n4
  rw [← hd] at form
  have cc := chain_arithmetic d a b c e l h (form ▸ pol)
  have n9 : 9≤Fintype.card α := by
    by_contra! ns
    have ne : Fintype.card α=8 := by omega
    have ha : d=16 := by omega
    have ht := cc.1
    have hk := cc.2
    have hl' : l=14 := by omega
    have hh' : h=18 := by omega
    rw [hl',hh'] at ht hk
    rw [ha] at form
    exact Q.no_eight ne a b c e pa pb pc pe form (by linarith) (by linarith)
  have gaps := score_gaps (a:ℤ) b c e l h (by exact_mod_cast pb) (by exact_mod_cast pc) (by omega) cc.1 cc.2
  let p : ℚ := b
  let q : ℚ := ((h-(a:ℤ)-b:ℤ):ℚ)
  let f := fun X => indicator (Q.L X) 0
  let g := fun X => levelValue p q (Q.L X)
  have allTriples (z : Fin 3→ℚ) : ∃ H : Finset α → ℚ, ∀ X : Finset α, X.card=4 → z (Q.L X)=pickSum 3 H X := by
    obtain ⟨r,hr⟩ := plus_four_surjective Q.M d l h pol (by omega) (by omega) (by omega) z
    refine ⟨through 4 (fun Y => r (Q.L Y)),?_⟩
    intro X hX
    rw [pick_through_four _ _ hX,Q.action _ _ hX,hr]
  have gform (X : Finset α) (hX : X.card=4) : g X=adjacency f X-((Fintype.card α:ℚ)-10)*f X := by
    change levelValue p q (Q.L X)=adjacency (fun Y => indicator (Q.L Y) 0) X-_*indicator (Q.L X) 0
    rw [Q.action (fun k => indicator k 0) _ hX]
    simp only [indicator,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
    generalize Q.L X=z
    rw [form]
    fin_cases z
    · change p+q = ((d-(a:ℤ):ℤ):ℚ) - ((Fintype.card α:ℚ)-10)
      dsimp [p,q]; push_cast; exact_mod_cast (show (b:ℤ)+(h-a-b)=d-a-((Fintype.card α:ℤ)-10) by omega)
    · change p=(b:ℚ)-0
      simp [p]
    · change 0=(0:ℚ)-0
      ring
  obtain ⟨H,hH⟩ := allTriples (fun k => indicator k 0)
  let W := fun U => 2*through 3 H U
  have pairs (X : Finset α) (hX : X.card=4) : g X=pickSum 2 W X := by
    rw [gform _ hX,← triples_to_pairs H X hX n4]
    have eq : adjacency f X=adjacency (pickSum 3 H) X := by
      apply sum_congr rfl
      intro Y hy
      exact hH Y (mem_nbrs.mp hy).1
    rw [eq,show f X=pickSum 3 H X from hH X hX]
  have massG (i : α) : pointMass i g=pointMass i (adjacency f)-((Fintype.card α:ℚ)-10)*pointMass i f := by
    unfold pointMass
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro X hx
    by_cases hi : i∈X <;> simp [hi,gform X (mem_layerSets.mp hx)]
  have hp : 0<p := by dsimp [p]; exact_mod_cast pb
  have hq : q≠0 := by dsimp [q]; exact_mod_cast gaps.2
  have hu : p+q≠0 := by
    dsimp [p,q]
    push_cast
    exact_mod_cast (show (b:ℤ)+(h-a-b)≠0 by omega)
  refine ⟨n9,⟨{
    L := Q.L
    p := p
    q := q
    hp := hp
    hq := hq
    hu := hu
    triples := allTriples
    weights := W
    pairs := pairs
    mixed := Q.not_twins
    edge := ?_
    balance := ?_
  }⟩⟩
  · intro s i j hs ni nj
    by_cases ij : i=j
    · subst j; constructor <;> rintro ⟨a,b⟩ <;> omega
    have eq : insert i s ∩ insert j s=s := by ext x; simp; grind
    exact Q.edge (by simp [ni,hs]) (mem_nbrs.mpr ⟨by simp [nj,hs],by rw [eq,hs]⟩)
  · intro i j ij
    refine ⟨point_to_difference f ij (Q.balance0 i j),point_to_difference g ij ?_⟩
    have bf : pointMass i f=pointMass j f := Q.balance0 i j
    rw [massG,massG,mass_adjacency i f n4,mass_adjacency j f n4,bf]

end X1Johnson

namespace X1Johnson
open Finset OMA.S_arxiv_2210_11184

noncomputable def extendLabel {n : ℕ} (L : Vertex n→Fin 3) (X : Finset (Fin n)) : Fin 3 :=
  if hx : X.card=4 then L ⟨X,hx⟩ else 0

@[simp] theorem extend_val {n : ℕ} (L : Vertex n→Fin 3) (X : Vertex n) : extendLabel L X.val=L X := by
  obtain ⟨S,hS⟩ := X
  simp [extendLabel,hS]

def pointEmbedding (n : ℕ) : Vertex n ↪ Finset (Fin n) := ⟨Subtype.val,Subtype.val_injective⟩

theorem transport_card {n : ℕ} (s : Finset (Vertex n)) (t : Finset (Finset (Fin n)))
    (sz : ∀ X∈t, X.card=4) (same : ∀ X : Vertex n, X∈s ↔ X.val∈t) : s.card=t.card := by
  have eq : s.map (pointEmbedding n)=t := by
    ext X
    rw [mem_map]
    constructor
    · rintro ⟨Y,hy,rfl⟩; exact (same Y).mp hy
    · intro hx; exact ⟨⟨X,sz X hx⟩,(same ⟨X,sz X hx⟩).mpr hx,rfl⟩
  rw [← eq,card_map]

theorem dist_zero_eq {n : ℕ} (x y : Vertex n) : johnsonDist x y=0 ↔ x=y := by
  have hi := card_le_card (inter_subset_left : x.val∩y.val ⊆ x.val)
  have hx := x.property
  have eq := intersection_full x.property y.property
  unfold johnsonDist
  constructor
  · intro h
    exact Subtype.ext (eq.mp (by omega))
  · rintro rfl
    simp [x.property]

theorem dist_one_eq {n : ℕ} (x y : Vertex n) : johnsonDist x y=1 ↔ (x.val∩y.val).card=3 := by
  unfold johnsonDist
  omega

theorem code_and_zero {n : ℕ} {C : Finset (Vertex n)} {L : Vertex n→Fin 3}
    (part : IsDistancePartition C L) (x : Vertex n) : x∈C ↔ L x=0 := by
  obtain ⟨near,lower⟩ := part.2 x
  constructor
  · intro hx
    have bound := lower x hx
    rw [(dist_zero_eq x x).mpr rfl] at bound
    exact Fin.ext (by omega)
  · intro h
    obtain ⟨y,hy,dy⟩ := near
    rw [h] at dy
    have eq := (dist_zero_eq x y).mp dy
    simpa [eq] using hy

theorem partition_step {n : ℕ} {C : Finset (Vertex n)} {L : Vertex n→Fin 3}
    (part : IsDistancePartition C L) {x y : Vertex n} (adj : johnsonDist x y=1) :
    ¬ (L x=0 ∧ L y=2) ∧ ¬ (L x=2 ∧ L y=0) := by
  have sw : johnsonDist y x=1 := by simpa [johnsonDist,inter_comm] using adj
  constructor
  · rintro ⟨hx,hy⟩
    have h := (part.2 y).2 x ((code_and_zero part _).mpr hx)
    rw [hy,sw] at h
    exact (by decide : ¬ (2:Fin 3).val≤1) h
  · rintro ⟨hx,hy⟩
    have h := (part.2 x).2 y ((code_and_zero part _).mpr hy)
    rw [hx,adj] at h
    exact (by decide : ¬ (2:Fin 3).val≤1) h

theorem partition_meets {n : ℕ} {C : Finset (Vertex n)} {L : Vertex n→Fin 3}
    (part : IsDistancePartition C L) (k : Fin 3) (hk : k=0 ∨ k=2) :
    ∃ x y : Vertex n, johnsonDist x y=1 ∧ L x=k ∧ L y=1 := by
  rcases hk with rfl | rfl
  · obtain ⟨y,hy⟩ := part.1 1
    obtain ⟨x,hx,hxy⟩ := (part.2 y).1
    rw [hy] at hxy
    exact ⟨x,y,by simpa [johnsonDist,inter_comm] using hxy,(code_and_zero part _).mp hx,hy⟩
  · obtain ⟨x,hx⟩ := part.1 2
    obtain ⟨z,hz,dz⟩ := (part.2 x).1
    rw [hx] at dz
    have inter : (x.val∩z.val).card=2 := by unfold johnsonDist at dz; change 4-_=2 at dz; omega
    have cx := x.property
    have cz := z.property
    have ex := card_sdiff_add_card_inter x.val z.val
    have ez := card_sdiff_add_card_inter z.val x.val
    rw [inter_comm z.val x.val] at ez
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<(x.val\z.val).card by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0<(z.val\x.val).card by omega)
    obtain ⟨ax,az⟩ := mem_sdiff.mp ha
    obtain ⟨bz,bx⟩ := mem_sdiff.mp hb
    let t := insert b (x.val.erase a)
    have nt : b∉x.val.erase a := fun h => bx (mem_of_mem_erase h)
    have ts : t.card=4 := by simp [t,nt,ax,cx]
    let y : Vertex n := ⟨t,ts⟩
    have step : t ∈ nbrs x.val := by
      rw [nbrs_image _ cx]
      exact mem_image.mpr ⟨(a,b),by simp [ax,bx],rfl⟩
    have adj := (dist_one_eq x y).mpr (mem_nbrs.mp step).2
    have iz : t∩z.val=insert b (x.val∩z.val) := by ext i; simp [t]; grind
    have yz : johnsonDist y z=1 := by
      apply (dist_one_eq _ _).mpr
      change (t∩z.val).card=3
      rw [iz,card_insert_of_notMem (by simp [bx]),inter]
    have ymin := (part.2 y).2 z hz
    rw [yz] at ymin
    have no := (partition_step part adj).2
    have ny : L y≠0 := fun hy => no ⟨hx,hy⟩
    exact ⟨x,y,adj,hx,by omega⟩

theorem bridge {n : ℕ} (C : Finset (Vertex n)) (L : Vertex n→Fin 3) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (design : IsDesign C 1) (part : IsDistancePartition C L) (quot : HasQuotient L M) :
    ∃ Q : RegularPartition (Fin n), Q.M=M := by
  classical
  obtain ⟨c,design⟩ := design
  let E := extendLabel L
  refine ⟨{ L:=E, M:=M, count:=?_,hit:=?_,edge:=?_,meets:=?_,balance0:=?_ },rfl⟩
  · intro X j hX
    let x : Vertex n := ⟨X,hX⟩
    change M (extendLabel L x.val) j=_
    rw [extend_val,quot x j]
    congr 1
    apply transport_card
    · intro Y hY; exact (mem_nbrs.mp (mem_filter.mp hY).1).1
    · intro Y
      simp only [mem_filter,mem_univ,true_and,mem_nbrs,dist_one_eq,E,extend_val,Y.property]
      simp [x]
  · intro j
    obtain ⟨x,hx⟩ := part.1 j
    exact ⟨x.val,x.property,(extend_val L x).trans hx⟩
  · intro X Y hX hY
    let x : Vertex n := ⟨X,hX⟩
    let y : Vertex n := ⟨Y,(mem_nbrs.mp hY).1⟩
    have adj := (dist_one_eq x y).mpr (mem_nbrs.mp hY).2
    simpa only [E,extendLabel,dif_pos hX,dif_pos (mem_nbrs.mp hY).1] using partition_step part adj
  · intro k hk
    obtain ⟨x,y,adj,hx,hy⟩ := partition_meets part k hk
    exact ⟨x.val,y.val,x.property,mem_nbrs.mpr ⟨y.property,(dist_one_eq _ _).mp adj⟩,(extend_val L x).trans hx,(extend_val L y).trans hy⟩
  · have mass (i : Fin n) : pointMass i (fun X => indicator (E X) 0) = (c:ℚ) := by
      have h := design {i} (card_singleton i)
      simp only [singleton_subset_iff] at h
      let t := (layerSets 4 : Finset (Finset (Fin n))).filter (fun X => i∈X ∧ E X=0)
      have ct : (C.filter (fun X => i∈X.val)).card=t.card := by
        apply transport_card
        · intro X hX; exact mem_layerSets.mp (mem_filter.mp hX).1
        · intro x; simp only [t,mem_filter,mem_layerSets,x.property,true_and,E,extend_val,code_and_zero part x]; tauto
      rw [← h,ct]
      unfold pointMass indicator t
      rw [card_filter]
      push_cast
      apply sum_congr rfl
      intro X _
      by_cases hi : i∈X <;> by_cases hz : E X=0 <;> simp [hi,hz]
    exact fun i j => (mass i).trans (mass j).symm

end X1Johnson

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_11184.main) := by
  rintro ⟨n,C,L,M,hn,design,_,part,quot,pol⟩
  obtain ⟨Q,hQ⟩ := X1Johnson.bridge C L M design part quot
  let d : ℤ := 4*((n:ℤ)-4)
  let l : ℤ := 2*(n:ℤ)-2
  let h : ℤ := 3*(n:ℤ)-6
  have t0 : OMA.S_arxiv_2210_11184.theta n 0=d := by unfold OMA.S_arxiv_2210_11184.theta d; push_cast; ring
  have t2 : OMA.S_arxiv_2210_11184.theta n 2=d-l := by unfold OMA.S_arxiv_2210_11184.theta d l; push_cast; ring
  have t3 : OMA.S_arxiv_2210_11184.theta n 3=d-h := by unfold OMA.S_arxiv_2210_11184.theta d h; push_cast; ring
  rw [t0,t2,t3,← hQ] at pol
  obtain ⟨big,⟨P⟩⟩ := Q.as_palette (by simpa using hn) d l h (by simp [d]) (by simp [l]) (by simp [h]) pol
  exact P.impossible big
