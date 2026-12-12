import OMAStatements.S_oeis_a007972
namespace OMA.S_oeis_a007972

def q0 (a b t : Nat) := if a ≤ t ∧ t ≤ b then a+b-t else t

def q1 (m : Nat) (f : Nat → Nat) : Prop :=
  ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ m ∧ f = q0 i j

def q2 (m : Nat) : Set (Nat → Nat) :=
  {f | f ≠ id ∧ ¬q1 m f ∧ ∃ g h, q1 m g ∧ q1 m h ∧ f = g ∘ h}

def q3 (m : Nat) : Set (Nat → Nat) :=
  {f ∈ q2 m | f 1 ≠ 1 ∧ f m ≠ m}

theorem q4 {a b t : Nat} : q0 a b (q0 a b t) = t := by
  unfold q0
  split_ifs <;> omega

def q5 (w : List Nat) (t : Nat) :=
  if h : 1 ≤ t ∧ t ≤ w.length then w[t-1]'(by omega) + 1 else t

theorem q6 (m : Nat) : q5 (List.range m) = id := by
  funext t
  unfold q5
  split <;> simp_all [List.getElem_range]

theorem q7 {w v : List Nat} (hlen : w.length = v.length)
    (h : q5 w = q5 v) : w = v := by
  apply List.ext_getElem hlen
  intro i hi hi'
  have ht := congrFun h (i+1)
  simpa [q5, show i+1 ≤ w.length by omega, show i+1 ≤ v.length by omega] using ht

theorem q8 (a b c : List Nat) :
    q5 (a ++ b.reverse ++ c) =
      q5 (a ++ b ++ c) ∘ q0 (a.length+1) (a.length+b.length) := by
  funext t
  simp only [Function.comp_apply, q0]
  by_cases h₀ : t = 0
  · subst t
    simp [q5]
  by_cases hl : t ≤ a.length
  · have h : ¬(a.length+1 ≤ t ∧ t ≤ a.length+b.length) := by omega
    rw [if_neg h]
    simp only [q5, List.length_append, List.length_reverse]
    split_ifs
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
    · rfl
  by_cases hr : a.length+b.length < t
  · have h : ¬(a.length+1 ≤ t ∧ t ≤ a.length+b.length) := by omega
    rw [if_neg h]
    simp only [q5, List.length_append, List.length_reverse]
    split_ifs
    · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_reverse]
    · rfl
  have h : a.length+1 ≤ t ∧ t ≤ a.length+b.length := by omega
  rw [if_pos h]
  simp only [q5, List.length_append, List.length_reverse]
  split_ifs <;> try omega
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
      List.getElem_reverse, List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by omega)]
  congr 2
  omega

theorem q9 {u v : List Nat} (h : RevStep u v) :
    v.length = u.length ∧ ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ u.length ∧
       q5 v = q5 u ∘ q0 i j := by
  obtain ⟨a,b,c,hb,rfl,rfl⟩ := h
  refine ⟨by simp, a.length+1, a.length+b.length, by omega, by omega, by simp, ?_⟩
  exact q8 a b c

theorem qa (u : List Nat) {i j : Nat} (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ u.length) : ∃ v, RevStep u v ∧
      q5 v = q5 u ∘ q0 i j := by
  let a := u.take (i-1)
  let b := (u.drop (i-1)).take (j-(i-1))
  let c := (u.drop (i-1)).drop (j-(i-1))
  have ha : a.length = i-1 := by simp [a, Nat.min_eq_left (by omega : i-1 ≤ u.length)]
  have hb : b.length = j-(i-1) := by
    simp [b, Nat.min_eq_left (by omega : j-(i-1) ≤ u.length-(i-1))]
  have hu : u = a++b++c := by simp [a,b,c,List.append_assoc]
  refine ⟨a++b.reverse++c, ⟨a,b,c,by omega,hu,rfl⟩, ?_⟩
  rw [q8, ←hu, ha, hb]
  congr 2 <;> omega

theorem qb {u v : List Nat} : RevStep u v ↔
    v.length = u.length ∧ ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ u.length ∧
       q5 v = q5 u ∘ q0 i j := by
  refine ⟨q9, ?_⟩
  rintro ⟨hlen,i,j,hi,hij,hj,he⟩
  obtain ⟨v',hv',he'⟩ := qa u hi hij hj
  obtain rfl : v = v' := q7 (hlen.trans (q9 hv').1.symm) (he.trans he'.symm)
  exact hv'

theorem qc {m : Nat} {v : List Nat} (hv : v ∈ distTwoPerms m) :
    v.length = m := by
  obtain ⟨_,_,u,hu,hv⟩ := hv
  have hh := (q9 hv).1.trans (q9 hu).1
  simpa using hh

theorem qd (m : Nat) : q5 '' distTwoPerms m = q2 m := by
  ext f
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hlen := qc hw
    obtain ⟨hid,hone,u,hu,hw⟩ := hw
    obtain ⟨huL,i,j,hi,hij,hj,he⟩ := q9 hu
    obtain ⟨_,k,l,hk,hkl,hl,hf⟩ := q9 hw
    simp only [List.length_range, q6, Function.id_comp] at huL hj he
    refine ⟨?_,?_,_,_,⟨i,j,hi,hij,hj,rfl⟩,⟨k,l,hk,hkl,by omega,rfl⟩,he ▸ hf⟩
    · intro he
      apply hid
      exact q7 (by simpa using hlen) (he.trans (q6 m).symm)
    · rintro ⟨a,b,ha,hab,hb,hw⟩
      apply hone
      apply qb.mpr
      simpa only [List.length_range, q6, Function.id_comp] using
        And.intro hlen (Exists.intro a (Exists.intro b ⟨ha,hab,hb,hw⟩))
  · rintro ⟨hid,hone,g,h,⟨i,j,hi,hij,hj,rfl⟩,⟨k,l,hk,hkl,hl,rfl⟩,rfl⟩
    obtain ⟨u,hu,heu⟩ := qa (List.range m) hi hij (by simpa using hj)
    obtain ⟨w,hw,hew⟩ := qa u hk hkl (by
      have huL := (q9 hu).1
      simp only [List.length_range] at huL
      omega)
    simp only [q6, Function.id_comp] at heu
    rw [heu] at hew
    refine ⟨w,⟨?_,?_,u,hu,hw⟩,hew⟩
    · intro he
      apply hid
      rw [←hew,he,q6]
    · intro he
      obtain ⟨_,a,b,ha,hab,hb,heab⟩ := q9 he
      simp only [List.length_range, q6, Function.id_comp] at hb heab
      exact hone ⟨a,b,ha,hab,hb,hew.symm.trans heab⟩

theorem qe (m : Nat) : (distTwoPerms m).ncard = (q2 m).ncard := by
  rw [← qd]
  exact (Set.InjOn.ncard_image (fun a ha b hb => q7
    ((qc ha).trans (qc hb).symm))).symm

theorem qf {i j k l : Nat} (hij : i < j) (hkl : k < l)
    (h : q0 i j = q0 k l) : i = k ∧ j = l := by
  have hi := congrFun h i
  have hk := congrFun h k
  unfold q0 at hi hk
  split_ifs at hi hk <;> omega

def qg (m a b t : Nat) := q0 1 a (q0 b m t)
def qh (m a b t : Nat) := q0 b m (q0 1 a t)

theorem qi {m a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    qg m a b 1 = a := by
  unfold qg q0
  split_ifs <;> omega

theorem qj {m a b : Nat} (ha : a < m) (hb : 2 ≤ b) (hbm : b < m) :
    qg m a b m = if b ≤ a then a+1-b else b := by
  unfold qg q0
  split_ifs <;> omega

theorem qk {m a b c d : Nat} (ha : 2 ≤ a) (ham : a < m) (hb : 2 ≤ b) (hbm : b < m)
    (hc : 2 ≤ c) (hcm : c < m) (hd : 2 ≤ d) (hdm : d < m)
    (h : qg m a b = qg m c d) : a = c ∧ b = d := by
  have hf := congrFun h 1
  have hl := congrFun h m
  rw [qi ha hb, qi hc hd] at hf
  rw [qj ham hb hbm, qj hcm hd hdm] at hl
  split_ifs at hl <;> omega

theorem ql {m a b c d : Nat} (ha : 2 ≤ a) (ham : a < m) (hb : 2 ≤ b) (hbm : b < m)
    (hc : 2 ≤ c) (hcm : c < m) (hd : 2 ≤ d) (hdm : d < m)
    (h : qh m a b = qh m c d) : a = c ∧ b = d := by
  apply qk ha ham hb hbm hc hcm hd hdm
  funext x
  have he := congrFun h (qg m a b x)
  unfold qg qh at *
  have h2 := congrArg (q0 1 c ∘ q0 d m) he
  simpa [Function.comp_def, q4] using h2.symm

theorem qm {m a b c d : Nat} (hm : 5 ≤ m)
    (ha : 2 ≤ a) (ham : a < m) (hb : 2 ≤ b) (hbm : b < m)
    (hc : 2 ≤ c) (hcm : c < m) (hd : 2 ≤ d) (hdc : d ≤ c) :
    qg m a b ≠ qh m c d := by
  intro h
  have hf := congrFun h 1
  have hl := congrFun h m
  rw [qi ha hb] at hf
  rw [qj ham hb hbm] at hl
  have hs : a = d+m-c := by
    unfold qh q0 at hf
    split_ifs at hf <;> omega
  have ht : d = a+1-b := by
    unfold qh q0 at hl
    split_ifs at hl <;> omega
  have hn := congrFun h 2
  have key : b = 2 ∧ a = m-1 := by
    unfold qg qh q0 at hn
    split_ifs at hn <;> omega
  obtain ⟨rfl, rfl⟩ := key
  have hp := congrFun h (m-1)
  unfold qg qh q0 at hp
  split_ifs at hp <;> omega

def qn (m i j t : Nat) := q0 1 m (q0 i j t)

theorem qo {m i j k l : Nat} (hij : i < j) (hkl : k < l)
    (h : qn m i j = qn m k l) : i = k ∧ j = l := by
  apply qf hij hkl
  funext t
  have ht := congrArg (q0 1 m) (congrFun h t)
  simpa [qn, q4] using ht

theorem qp {m a b i j : Nat} (hm : 5 ≤ m)
    (ha : 2 ≤ a) (ham : a < m) (hb : 2 ≤ b) (hbm : b < m)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m) (hpart : i ≠ 1 ∨ j ≠ m) :
    qn m i j ≠ qg m a b := by
  intro h
  have hf := congrFun h 1
  rw [qi ha hb] at hf
  have hfi : i = 1 ∧ a = 1+m-j := by
    unfold qn q0 at hf
    split_ifs at hf <;> omega
  obtain ⟨rfl, hfj⟩ := hfi
  have hl := congrFun h m
  rw [qj ham hb hbm] at hl
  have hba : b = a := by
    unfold qn q0 at hl
    split_ifs at hl <;> omega
  have hn := congrFun h 2
  unfold qn qg q0 at hn
  split_ifs at hn <;> omega

theorem qq {m a b i j : Nat} (hm : 5 ≤ m)
    (ha : 2 ≤ a) (ham : a < m) (hb : 2 ≤ b) (hba : b ≤ a)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m) (hpart : i ≠ 1 ∨ j ≠ m) :
    qn m i j ≠ qh m a b := by
  intro h
  have hl := congrFun h m
  have hfj : j = m ∧ b = 1+m-i := by
    unfold qn qh q0 at hl
    split_ifs at hl <;> omega
  obtain ⟨rfl, hbi⟩ := hfj
  have hf := congrFun h 1
  have hab : a = b := by
    unfold qn qh q0 at hf
    split_ifs at hf <;> omega
  have hn := congrFun h (j-1)
  unfold qn qh q0 at hn
  split_ifs at hn <;> omega

open Finset

def qr (m : Nat) : Finset (Nat × Nat) :=
  ((((Icc 1 m) ×ˢ (Icc 1 m)).filter fun p => p.1 < p.2)).erase (1,m)
def qs (m : Nat) : Finset (Nat × Nat) :=
  (Ico 2 m) ×ˢ (Ico 2 m)
def qt (m : Nat) : Finset (Nat × Nat) :=
  (qs m).filter fun p => ¬p.1 < p.2

theorem qu {m i j : Nat} : (i,j) ∈ qr m ↔
    1 ≤ i ∧ i < j ∧ j ≤ m ∧ (i ≠ 1 ∨ j ≠ m) := by
  simp [qr, Prod.ext_iff]
  omega

theorem qv {m a b : Nat} : (a,b) ∈ qs m ↔ 2 ≤ a ∧ a < m ∧ 2 ≤ b ∧ b < m := by
  simp [qs, and_assoc]

theorem qw {m a b : Nat} : (a,b) ∈ qt m ↔ 2 ≤ a ∧ a < m ∧ 2 ≤ b ∧ b ≤ a := by
  simp only [qt, mem_filter, qv, not_lt]
  omega

noncomputable def qx (m : Nat) : Finset (Nat → Nat) := by
  classical
  exact ((qr m).image fun p => qn m p.1 p.2) ∪
    ((qs m).image fun p => qg m p.1 p.2) ∪
    ((qt m).image fun p => qh m p.1 p.2)

theorem qy (m : Nat) (hm : 5 ≤ m) :
    (qx m).card = (qr m).card + (qs m).card + (qt m).card := by
  classical
  let f (p : Nat × Nat) := qn m p.1 p.2
  let g (p : Nat × Nat) := qg m p.1 p.2
  let t (p : Nat × Nat) := qh m p.1 p.2
  have fa : Set.InjOn f (qr m) := by
    rintro ⟨i,j⟩ hi ⟨k,l⟩ hk he
    obtain ⟨rfl,rfl⟩ := qo (qu.mp hi).2.1 (qu.mp hk).2.1 he
    rfl
  have ga : Set.InjOn g (qs m) := by
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
    obtain ⟨ha,ham,hb,hbm⟩ := qv.mp hx
    obtain ⟨hc,hcm,hd,hdm⟩ := qv.mp hy
    obtain ⟨rfl,rfl⟩ := qk ha ham hb hbm hc hcm hd hdm he
    rfl
  have ta : Set.InjOn t (qt m) := by
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
    obtain ⟨ha,ham,hb,hba⟩ := qw.mp hx
    obtain ⟨hc,hcm,hd,hdc⟩ := qw.mp hy
    obtain ⟨rfl,rfl⟩ := ql ha ham hb (by omega) hc hcm hd (by omega) he
    rfl
  have fg : Disjoint ((qr m).image f) ((qs m).image g) := by
    apply disjoint_left.mpr
    intro w hw hv
    obtain ⟨⟨i,j⟩,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨⟨a,b⟩,hy,he⟩ := mem_image.mp hv
    obtain ⟨hi,hij,hj,hpart⟩ := qu.mp hx
    obtain ⟨ha,ham,hb,hbm⟩ := qv.mp hy
    exact qp hm ha ham hb hbm hi hij hj hpart he.symm
  have ft : Disjoint ((qr m).image f) ((qt m).image t) := by
    apply disjoint_left.mpr
    intro w hw hv
    obtain ⟨⟨i,j⟩,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨⟨a,b⟩,hy,he⟩ := mem_image.mp hv
    obtain ⟨hi,hij,hj,hpart⟩ := qu.mp hx
    obtain ⟨ha,ham,hb,hba⟩ := qw.mp hy
    exact qq hm ha ham hb hba hi hij hj hpart he.symm
  have gt : Disjoint ((qs m).image g) ((qt m).image t) := by
    apply disjoint_left.mpr
    intro w hw hv
    obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨⟨c,d⟩,hy,he⟩ := mem_image.mp hv
    obtain ⟨ha,ham,hb,hbm⟩ := qv.mp hx
    obtain ⟨hc,hcm,hd,hdc⟩ := qw.mp hy
    exact qm hm ha ham hb hbm hc hcm hd hdc he.symm
  change (((qr m).image f ∪ (qs m).image g) ∪ (qt m).image t).card = _
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ft,gt⟩), card_union_of_disjoint fg,
    card_image_of_injOn fa, card_image_of_injOn ga, card_image_of_injOn ta]

theorem qz (m : Nat) (hm : 5 ≤ m) :
    (qx m).card = 2*(m-1)*(m-2) := by
  rw [qy m hm]
  let outer := (Icc 1 m)
  let inner := (Ico 2 m)
  have hf : (qr m).card + 1 = m.choose 2 := by
    have h : (1,m) ∈ (outer ×ˢ outer).filter (fun p => p.1 < p.2) := by simp [outer]; omega
    have he := card_erase_add_one h
    simpa [qr, outer, card_product_filter_lt, Nat.card_Icc] using he
  have hg : (qs m).card = (m-2)*(m-2) := by simp [qs]
  have ht : (m-2).choose 2 + (qt m).card = (qs m).card := by
    have he := card_filter_add_card_filter_not (s := qs m) (p := fun p => p.1 < p.2)
    simpa [qs, qt, card_product_filter_lt] using he
  obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
  have hc : (k+2).choose 2 = k.choose 2 + 2*k+1 := by
    rw [Nat.choose_succ_succ (k+1) 1, Nat.choose_succ_succ k 1]
    simp
    omega
  simp only [Nat.add_sub_cancel] at *
  have hs : k+2-1 = k+1 := by omega
  rw [hs]
  nlinarith only [hf, hg, ht, hc]

theorem qA {m i j : Nat} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m) :
    q0 i j ∘ q0 1 m = qn m (1+m-j) (1+m-i) := by
  funext t
  unfold qn Function.comp q0
  split_ifs <;> omega

theorem qB {m a b : Nat} (hab : a < b) (hb : b ≤ m) :
    qh m a b = qg m a b := by
  funext t
  unfold qg qh q0
  split_ifs <;> omega

theorem qC {m i j k l : Nat} (hm : 5 ≤ m)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m) (hk : 1 ≤ k) (hkl : k < l) (hl : l ≤ m)
    (hne : (i,j) ≠ (k,l))
    (hleft : i = 1 ∨ k = 1) (hright : j = m ∨ l = m) :
    q0 i j ∘ q0 k l ∈ qx m := by
  classical
  simp only [qx, mem_union, mem_image]
  rcases hleft with rfl | rfl <;> rcases hright with rfl | rfl
  · left; left
    exact ⟨(k,l), qu.mpr ⟨hk,hkl,hl,by simp [Prod.ext_iff] at hne; omega⟩,rfl⟩
  · by_cases hk1 : k = 1
    · subst k
      left; left
      refine ⟨(1+l-j,1+l-1),qu.mpr ⟨by omega,by omega,by omega,?_⟩,?_⟩
      · simp [Prod.ext_iff] at hne
        omega
      · exact (qA hi hij hj).symm
    by_cases hjl : j = l
    · subst j
      left; left
      exact ⟨(k,l), qu.mpr ⟨hk,hkl,le_refl _,Or.inl hk1⟩,rfl⟩
    left; right
    exact ⟨(j,k),qv.mpr ⟨by omega,by omega,by omega,by omega⟩,rfl⟩
  · by_cases hi1 : i = 1
    · subst i
      left; left
      refine ⟨(1,l),qu.mpr ⟨by omega,by omega,hl,?_⟩,rfl⟩
      simp [Prod.ext_iff] at hne
      omega
    by_cases hlj : l = j
    · subst l
      left; left
      refine ⟨(1+j-j,1+j-i),qu.mpr ⟨by omega,by omega,by omega,by omega⟩,?_⟩
      exact (qA hi hij (by omega)).symm
    by_cases hsep : l < i
    · left; right
      refine ⟨(l,i),qv.mpr ⟨by omega,by omega,by omega,by omega⟩,?_⟩
      exact (qB hsep (by omega)).symm
    right
    exact ⟨(l,i),qw.mpr ⟨by omega,by omega,by omega,by omega⟩,rfl⟩
  · left; left
    refine ⟨(1+l-j,1+l-i),qu.mpr ⟨by omega,by omega,by omega,?_⟩,?_⟩
    · simp [Prod.ext_iff] at hne
      omega
    · exact (qA hi hij hj).symm

theorem qD {m i j : Nat} (hm : 5 ≤ m) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ m) (hp : i ≠ 1 ∨ j ≠ m) :
    qn m i j 1 ≠ 1 ∧ qn m i j m ≠ m := by
  unfold qn q0
  split_ifs <;> omega

theorem qE {m a b : Nat} (ha : 2 ≤ a) (ham : a < m) (hb : 2 ≤ b) (hbm : b < m) :
    qg m a b 1 ≠ 1 ∧ qg m a b m ≠ m := by
  rw [qi ha hb, qj ham hb hbm]
  split_ifs <;> omega

theorem qF {m a b : Nat} (ha : 2 ≤ a) (ham : a < m) (hb : 2 ≤ b) (hba : b ≤ a) :
    qh m a b 1 ≠ 1 ∧ qh m a b m ≠ m := by
  unfold qh q0
  split_ifs <;> omega

theorem qG {m i j : Nat} (_hi : 1 ≤ i) (hij : i < j)
    (_hj : j ≤ m) : qn m i j ≠ q0 1 m := by
  intro he
  have hn := congrArg (q0 1 m) (congrFun he i)
  simp only [qn, q4] at hn
  unfold q0 at hn
  split_ifs at hn <;> omega

theorem qH (m : Nat) (hm : 5 ≤ m) : q3 m = (qx m : Set (Nat → Nat)) := by
  classical
  ext f
  constructor
  · rintro ⟨⟨hid,_,g,h,⟨i,j,hi,hij,hj,rfl⟩,⟨k,l,hk,hkl,hl,rfl⟩,rfl⟩,h1,hmv⟩
    apply qC hm hi hij hj hk hkl hl
    · rintro he
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp he
      apply hid
      funext t
      exact q4
    · by_contra! he
      apply h1
      simp [Function.comp_apply,q0, show ¬k ≤ 1 by omega,show ¬i ≤ 1 by omega]
    · by_contra! he
      apply hmv
      simp [Function.comp_apply,q0, show ¬m ≤ l by omega,show ¬m ≤ j by omega]
  · intro hf
    have hn : f 1 ≠ 1 ∧ f m ≠ m ∧ f ≠ q0 1 m ∧
        ∃ g h, q1 m g ∧ q1 m h ∧ f = g ∘ h := by
      change f ∈ qx m at hf
      simp only [qx, mem_union, mem_image] at hf
      rcases hf with ((⟨⟨i,j⟩,hp,rfl⟩ | ⟨⟨a,b⟩,hp,rfl⟩) | ⟨⟨a,b⟩,hp,rfl⟩)
      · obtain ⟨hi,hij,hj,hp⟩ := qu.mp hp
        have he := qD hm hi hij hj hp
        exact ⟨he.1,he.2,qG hi hij hj,_,_,
          ⟨1,m,by omega,by omega,by omega,rfl⟩,⟨i,j,hi,hij,hj,rfl⟩,rfl⟩
      · obtain ⟨ha,ham,hb,hbm⟩ := qv.mp hp
        have he := qE ha ham hb hbm
        refine ⟨he.1,he.2,?_,_,_,⟨1,a,by omega, by omega, by omega,rfl⟩,
          ⟨b,m,by omega,by omega,by omega,rfl⟩,rfl⟩
        intro heq
        have ht := congrFun heq 1
        rw [qi ha hb] at ht
        simp [q0, show 1 ≤ m by omega] at ht
        omega
      · obtain ⟨ha,ham,hb,hba⟩ := qw.mp hp
        have he := qF ha ham hb hba
        refine ⟨he.1,he.2,?_,_,_,⟨b,m,by omega,by omega,by omega,rfl⟩,
          ⟨1,a,by omega,by omega,by omega,rfl⟩,rfl⟩
        intro heq
        have ht := congrFun heq m
        unfold qh q0 at ht
        split_ifs at ht <;> omega
    obtain ⟨h1,hmv,hfull,hprod⟩ := hn
    refine ⟨⟨fun he => h1 (by rw [he]; rfl),?_,hprod⟩,h1,hmv⟩
    rintro ⟨i,j,hi,hij,hj,rfl⟩
    have he : i = 1 ∧ j = m := by
      unfold q0 at h1 hmv
      split_ifs at h1 hmv <;> omega
    obtain ⟨rfl,rfl⟩ := he
    exact hfull rfl

theorem qI (m : Nat) (hm : 5 ≤ m) : (q3 m).ncard = 2*(m-1)*(m-2) := by
  rw [qH m hm, Set.ncard_coe_finset, qz m hm]

theorem qJ (m : Nat) :
    {f ∈ q2 (m+1) | f (m+1) = m+1} = q2 m := by
  have mono {f : Nat → Nat} (h : q1 m f) : q1 (m+1) f := by
    obtain ⟨a,b,ha,hab,hb,rfl⟩ := h
    exact ⟨a,b,ha,hab,by omega,rfl⟩
  have fix {f : Nat → Nat} (h : q1 m f) : f (m+1) = m+1 := by
    obtain ⟨a,b,ha,hab,hb,rfl⟩ := h
    simp [q0, show ¬ m+1 ≤ b by omega]
  ext f
  constructor
  · rintro ⟨⟨hid,hone,_,_,⟨a,b,ha,hab,hb,rfl⟩,⟨c,d,hc,hcd,hd,rfl⟩,rfl⟩,hf⟩
    have he := congrArg (q0 a b) hf
    simp only [Function.comp_apply,q4] at he
    have he' : b ≤ m ∧ d ≤ m ∨ a = c ∧ b = d := by
      unfold q0 at he
      split_ifs at he <;> omega
    obtain ⟨hb',hd'⟩ | ⟨rfl,rfl⟩ := he'
    · exact ⟨hid,fun h => hone (mono h),_,_,⟨a,b,ha,hab,hb',rfl⟩,⟨c,d,hc,hcd,hd',rfl⟩,rfl⟩
    · exact False.elim (hid (funext fun _ => q4))
  · rintro ⟨hid,hone,g,h,hg,hh,rfl⟩
    have hfix : (g ∘ h) (m+1) = m+1 := by simp [fix hh,fix hg]
    refine ⟨⟨hid,?_,g,h,mono hg,mono hh,rfl⟩,hfix⟩
    rintro ⟨a,b,ha,hab,hb,he⟩
    rw [he] at hfix
    have hb' : b ≤ m := by unfold q0 at hfix; split_ifs at hfix <;> omega
    exact hone ⟨a,b,ha,hab,hb',he⟩

def qK (m : Nat) (f : Nat → Nat) (t : Nat) :=
  q0 1 m (f (q0 1 m t))

theorem qL (m : Nat) (f : Nat → Nat) : qK m (qK m f) = f := by
  funext t
  simp [qK,q4]

theorem qM (m : Nat) : qK m id = id := by
  funext t
  simp [qK,q4]

theorem qN (m : Nat) (f g : Nat → Nat) :
    qK m (f ∘ g) = qK m f ∘ qK m g := by
  funext t
  simp [qK,q4]

theorem qO {m : Nat} {f : Nat → Nat} (hf : q1 m f) : q1 m (qK m f) := by
  obtain ⟨a,b,ha,hab,hb,rfl⟩ := hf
  refine ⟨1+m-b,1+m-a,by omega,by omega,by omega,?_⟩
  funext t
  unfold qK q0
  split_ifs <;> omega

theorem qP {m : Nat} {f : Nat → Nat} (hf : f ∈ q2 m) :
    qK m f ∈ q2 m := by
  obtain ⟨hid,hone,g,h,hg,hh,rfl⟩ := hf
  refine ⟨fun he => hid ?_, fun he => hone ?_,_,_,qO hg,qO hh,qN ..⟩
  · simpa only [qL,qM] using congrArg (qK m) he
  · simpa only [qL] using qO he

theorem qQ {m : Nat} (hm : 1 ≤ m) (f : Nat → Nat) :
    qK m f 1 = 1 ↔ f m = m := by
  have h₁ : q0 1 m 1 = m := by simp [q0,hm]
  have h₂ : q0 1 m m = 1 := by simp [q0,hm]
  unfold qK
  rw [h₁]
  exact ⟨fun h => by simpa only [q4,h₁] using congrArg (q0 1 m) h,
    fun h => by rw [h,h₂]⟩

theorem qR (m : Nat) : {f ∈ q2 (m+1) | f 1 = 1}.ncard = (q2 m).ncard := by
  rw [← qJ m]
  have he : qK (m+1) '' {f ∈ q2 (m+1) | f (m+1) = m+1} =
      {f ∈ q2 (m+1) | f 1 = 1} := by
    ext f
    constructor
    · rintro ⟨g,⟨hg,hz⟩,rfl⟩
      exact ⟨qP hg,(qQ (by omega) _).2 hz⟩
    · rintro ⟨hg,hz⟩
      refine ⟨qK (m+1) f,⟨qP hg,?_⟩,qL ..⟩
      apply (qQ (by omega) _).1
      rwa [qL]
  rw [← he,Set.ncard_image_of_injective _ (Function.LeftInverse.injective (qL (m+1)))]

theorem qS (m : Nat) : (q2 m).Finite := by
  let op (p : Fin (m+1) × Fin (m+1)) := q0 p.1 p.2
  let pr (p : (Fin (m+1) × Fin (m+1)) × (Fin (m+1) × Fin (m+1))) := op p.1 ∘ op p.2
  apply (Set.finite_range pr).subset
  rintro f ⟨_,_,g,h,⟨a,b,ha,hab,hb,rfl⟩,⟨c,d,hc,hcd,hd,rfl⟩,rfl⟩
  exact ⟨((⟨a,by omega⟩,⟨b,by omega⟩),(⟨c,by omega⟩,⟨d,by omega⟩)),rfl⟩

theorem qT (m : Nat) : (q2 (m+2)).ncard + (q2 m).ncard =
    2*(q2 (m+1)).ncard + (q3 (m+2)).ncard := by
  let S := q2 (m+2)
  let A := {f ∈ S | f 1 = 1}
  let B := {f ∈ S | f (m+2) = m+2}
  have ha : A ⊆ S := fun _ h => h.1
  have hb : B ⊆ S := fun _ h => h.1
  have hfin : S.Finite := qS _
  have hu := Set.ncard_union_add_ncard_inter A B (hfin.subset ha) (hfin.subset hb)
  have hd := Set.ncard_sdiff_add_ncard_of_subset (Set.union_subset ha hb) hfin
  have hac : A.ncard = (q2 (m+1)).ncard := qR _
  have hbe : B = q2 (m+1) := qJ _
  have hie : A ∩ B = {f ∈ q2 (m+1) | f 1 = 1} := by
    rw [← hbe]
    ext f
    change ((f ∈ S ∧ f 1 = 1) ∧ f ∈ B) ↔ f ∈ B ∧ f 1 = 1
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hb h.1,h.2⟩,h.1⟩⟩
  have hde : S \ (A ∪ B) = q3 (m+2) := by
    ext f
    change (f ∈ S ∧ ¬((f ∈ S ∧ f 1 = 1) ∨ (f ∈ S ∧ f (m+2) = m+2))) ↔
      f ∈ S ∧ f 1 ≠ 1 ∧ f (m+2) ≠ m+2
    tauto
  rw [hie,qR,hac,hbe] at hu
  rw [hde,hbe] at hd
  change S.ncard + (q2 m).ncard = _
  omega

def qU (w : List ℕ) : Finset (List ℕ) :=
  (Finset.range (w.length + 1)).biUnion fun i =>
    ((Finset.range ((w.drop i).length + 1)).filter fun t => 2 ≤ t).image fun t =>
      w.take i ++ ((w.drop i).take t).reverse ++ (w.drop i).drop t

theorem qV {u v : List ℕ} : v ∈ qU u ↔ RevStep u v := by
  simp only [qU, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i, _, t, ⟨ht, htwo⟩, rfl⟩
    refine ⟨u.take i, (u.drop i).take t, (u.drop i).drop t, ?_, ?_, rfl⟩
    · rw [List.length_take, min_eq_left ht]
      exact htwo
    · simp [List.append_assoc]
  · rintro ⟨a, b, c, hb, rfl, rfl⟩
    refine ⟨a.length, by simp, b.length, ⟨?_, hb⟩, ?_⟩ <;>
      simp [List.append_assoc]

def qW (m : ℕ) : Finset (List ℕ) :=
  let identity := List.range m
  let one := qU identity
  one.biUnion qU \ insert identity one

theorem qX (m : ℕ) : (distTwoPerms m).ncard = (qW m).card := by
  have h : distTwoPerms m = (qW m : Set (List ℕ)) := by
    ext w
    simp [qW, distTwoPerms, qV, and_comm, and_assoc]
  rw [h, Set.ncard_coe_finset]

theorem qY : (distTwoPerms 3).ncard = 2 := by rw [qX]; decide

theorem qZ : (distTwoPerms 4).ncard = 15 := by rw [qX]; decide

theorem z0 (s : ℕ → ℕ) (hone : s 1 = 2) (htwo : s 2 = 15)
    (hstep : ∀ n, 1 ≤ n → s (n+2) + s n = 2*s (n+1) + 2*(n+2)*(n+3)) :
    ∀ n, 1 ≤ n → s n = (n^4 + 6*n^3 + 11*n^2 - 12*n + 6)/6 := by
  let P (n : ℕ) := 6*s n + 12*n = n^4 + 6*n^3 + 11*n^2 + 6
  have hs (k : ℕ) : P (k+1) ∧ P (k+2) := by
    induction k with
    | zero => norm_num [P, hone, htwo]
    | succ k ih =>
      obtain ⟨ha, hb⟩ := ih
      refine ⟨hb, ?_⟩
      dsimp [P] at ha hb ⊢
      have h := hstep (k+1) (by omega)
      nlinarith only [ha, hb, h]
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨h, _⟩ := hs k
  dsimp [P] at h
  change s (k+1) = ((k+1)^4 + 6*(k+1)^3 + 11*(k+1)^2 - 12*(k+1) + 6)/6
  have hbound : 12*(k+1) ≤ (k+1)^4 + 6*(k+1)^3 + 11*(k+1)^2 := by
    nlinarith only [Nat.zero_le k, Nat.zero_le (k^2), Nat.zero_le (k^3), Nat.zero_le (k^4)]
  omega

end OMA.S_oeis_a007972

open OMA.S_oeis_a007972

theorem OMA.solution : type_of% @OMA.S_oeis_a007972.main := by
  apply z0 (fun n => (distTwoPerms (n+2)).ncard) qY qZ
  intro n hn
  have h := qT (n+2)
  rw [qI _ (by omega)] at h
  simp only [qe]
  have ha : n+2+2-1 = n+3 := by omega
  have hb : n+2+2-2 = n+2 := by omega
  rw [ha,hb] at h
  simpa only [Nat.add_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
