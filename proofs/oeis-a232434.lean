import OMAStatements.S_oeis_a232434

noncomputable section

namespace PartitionLimit

open Finset Polynomial

def q0 (N : ℕ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter (fun p => p.1 + p.2 + 2 ≤ N)

noncomputable def q1 (N : ℕ) : Finset YoungDiagram := by
  classical
  exact (q0 N).powerset.biUnion fun s =>
    if hs : IsLowerSet (s : Set (ℕ × ℕ)) then {⟨s, hs⟩} else ∅

def q2 (d : YoungDiagram) : ℕ := d.cells.sup (fun p => p.1 + p.2 + 2)

def q3 (d : YoungDiagram) : ℕ :=
  (d.cells.filter (fun p => p.1 + p.2 + 2 = q2 d)).sup (fun p => p.1 + 1)

def south (d : YoungDiagram) (r : ℕ) : YoungDiagram where
  cells := (d.cells.filter (fun p => r ≤ p.1)).image (fun p => (p.1 - r, p.2))
  isLowerSet := by
    intro b a hab hb
    simp only [Finset.mem_coe, mem_image, mem_filter] at hb ⊢
    obtain ⟨p, ⟨hp, hr⟩, rfl⟩ := hb
    refine ⟨(a.1 + r, a.2), ⟨?_, by omega⟩, ?_⟩
    · exact d.up_left_mem (by have := hab.1; omega) hab.2 hp
    · ext <;> simp

def east (d : YoungDiagram) (c : ℕ) : YoungDiagram :=
  (south d.transpose c).transpose

def q4 : ℕ → YoungDiagram → ℕ
  | 0, d => if d.cells = ∅ then 1 else 0
  | fuel + 1, d =>
      if d.cells = ∅ then 1 else
        (q2 d).choose (q3 d) *
          q4 fuel (south d (q3 d)) *
          q4 fuel (east d (q2 d - q3 d))

def weight (d : YoungDiagram) : ℕ := q4 d.card d

noncomputable def q5 (k : ℕ) : ℕ :=
  ∑ d ∈ (q1 (k + 1)).filter (fun d => d.card = k), weight d

noncomputable def q6 : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 =>
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1 - i.val),
        Polynomial.C ((n.choose i.val * (n - i.val).choose j.val : ℕ) : ℚ) *
          q6 i.val * q6 j.val *
            (Polynomial.X ^ (n - i.val - j.val) * q6 (n - i.val - j.val))
termination_by n => n
decreasing_by all_goals omega

def triangle (n : ℕ) : ℕ := n * (n - 1) / 2

noncomputable def q7 (k : ℕ) : ℚ := (q6 (k + 1)).coeff (triangle (k + 1) - k)

end PartitionLimit

namespace PartitionLimit

open Finset

def Fits (N : ℕ) (d : YoungDiagram) : Prop :=
  ∀ p ∈ d.cells, p.1 + p.2 + 2 ≤ N

lemma q8 {N a b : ℕ} :
    (a, b) ∈ q0 N ↔ a + b + 2 ≤ N := by
  simp only [q0, mem_filter, mem_product, mem_range]
  omega

lemma q9 {N : ℕ} {d : YoungDiagram} : d ∈ q1 N ↔ Fits N d := by
  classical
  simp only [q1, mem_biUnion, mem_powerset]
  constructor
  · rintro ⟨s, hs, hd⟩
    split_ifs at hd with h
    · have he := mem_singleton.mp hd
      subst d
      intro p hp
      exact q8.mp (hs hp)
    · simp at hd
  · intro hd
    refine ⟨d.cells, ?_, ?_⟩
    · intro p hp
      exact q8.mpr (hd p hp)
    · simp [d.isLowerSet]

lemma qa {N : ℕ} {d : YoungDiagram} : q2 d ≤ N ↔ Fits N d := by
  exact Finset.sup_le_iff

lemma qb {d : YoungDiagram} {p : ℕ × ℕ} (hp : p ∈ d.cells) :
    p.1 + p.2 + 2 ≤ q2 d :=
  Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2 + 2) hp

lemma qc {d : YoungDiagram} (hd : d.cells.Nonempty) : (0, 0) ∈ d.cells := by
  obtain ⟨p, hp⟩ := hd
  exact d.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hp

lemma qd {d : YoungDiagram} {a b : ℕ} (hp : (a,b) ∈ d.cells) :
    a + b + 2 ≤ d.card + 1 := by
  have hs : range (a+1) ×ˢ range (b+1) ⊆ d.cells := by
    intro p hp'
    simp only [mem_product, mem_range] at hp'
    exact d.up_left_mem (by omega) (by omega) hp
  have hc := Finset.card_le_card hs
  simp only [card_product, card_range] at hc
  change (a+1)*(b+1) ≤ d.card at hc
  nlinarith

lemma qe (d : YoungDiagram) : Fits (d.card + 1) d := by
  intro p hp
  exact qd hp

lemma qf {N M : ℕ} {d : YoungDiagram} (h : Fits N d) (hNM : N ≤ M) :
    Fits M d := fun p hp => (h p hp).trans hNM

lemma qg {d : YoungDiagram} (h : Fits 0 d) : d = ⊥ := by
  apply YoungDiagram.ext
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have := h p hp
  omega

lemma fits_one {d : YoungDiagram} (h : Fits 1 d) : d = ⊥ := by
  apply YoungDiagram.ext
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have := h p hp
  omega

lemma qh {d : YoungDiagram} {r a b : ℕ} :
    (a,b) ∈ (south d r).cells ↔ (a+r,b) ∈ d.cells := by
  simp only [south, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨x,y⟩, ⟨hp, hr⟩, he⟩
    have hx : x-r=a := congrArg Prod.fst he
    have hy : y=b := congrArg Prod.snd he
    have hx' : x=a+r := by omega
    simpa only [hx',hy] using hp
  · intro hp
    exact ⟨(a+r,b), ⟨hp, by omega⟩, by simp⟩

lemma qi {d : YoungDiagram} {r a b : ℕ} :
    (a,b) ∈ (east d r).cells ↔ (a,b+r) ∈ d.cells := by
  change (a,b) ∈ (south d.transpose r).transpose ↔ (a,b+r) ∈ d
  rw [YoungDiagram.mem_transpose]
  change (b,a) ∈ (south d.transpose r).cells ↔ (a,b+r) ∈ d
  rw [qh]
  exact YoungDiagram.mem_transpose

lemma qj {d : YoungDiagram} {r : ℕ} (hr : 0 < r)
    (hd : d.cells.Nonempty) : (south d r).card < d.card := by
  apply lt_of_le_of_lt (Finset.card_image_le)
  apply Finset.card_lt_card
  apply Finset.filter_ssubset.mpr
  exact ⟨(0,0), qc hd, by simpa using hr.ne'⟩

lemma qk (d : YoungDiagram) : d.transpose.card = d.card := by
  simp [YoungDiagram.card, YoungDiagram.transpose]

lemma ql {d : YoungDiagram} {r : ℕ} (hr : 0 < r)
    (hd : d.cells.Nonempty) : (east d r).card < d.card := by
  rw [east, qk]
  rw [← qk d]
  apply qj hr
  refine ⟨(0,0), ?_⟩
  exact YoungDiagram.mem_transpose.mpr (qc hd)

lemma qm {d : YoungDiagram} (hd : d.cells.Nonempty) :
    0 < q3 d ∧ q3 d < q2 d ∧
    (q3 d - 1, q2 d - q3 d - 1) ∈ d.cells := by
  classical
  have he : (d.cells.filter (fun p => p.1+p.2+2 = q2 d)).Nonempty := by
    obtain ⟨p, hp, he⟩ := Finset.sup_mem_of_nonempty
      (f := fun p : ℕ × ℕ => p.1+p.2+2) hd
    exact ⟨p, mem_filter.mpr ⟨hp, he⟩⟩
  obtain ⟨p, hp, hr⟩ := Finset.sup_mem_of_nonempty (f := fun p : ℕ × ℕ => p.1+1) he
  obtain ⟨hp, hh⟩ := mem_filter.mp hp
  change p.1+1 = q3 d at hr
  refine ⟨by omega, by omega, ?_⟩
  have ha : q3 d-1 = p.1 := by omega
  have hb : q2 d-q3 d-1 = p.2 := by omega
  simpa only [ha,hb] using hp

lemma qn (d : YoungDiagram) (a b : ℕ)
    (ha : d.card ≤ a) (hb : d.card ≤ b) : q4 a d = q4 b d := by
  classical
  induction h : d.card using Nat.strong_induction_on generalizing d a b with
  | h k ih =>
    by_cases hd : d.cells = ∅
    · cases a <;> cases b <;> simp [q4, hd]
    · have hne := Finset.nonempty_iff_ne_empty.mpr hd
      have hc : 0 < d.card := Finset.card_pos.mpr hne
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      obtain ⟨hr, hj, _⟩ := qm hne
      have hs := qj hr hne
      have he := ql (by omega : 0 < q2 d-q3 d) hne
      simp only [q4, hd, ↓reduceIte]
      rw [ih (south d (q3 d)).card (by omega) _ a b (by omega) (by omega) rfl,
          ih (east d (q2 d-q3 d)).card (by omega) _ a b (by omega) (by omega) rfl]

lemma qo : weight (⊥ : YoungDiagram) = 1 := by
  rfl

lemma qp {d : YoungDiagram} (hd : d.cells.Nonempty) :
    weight d = (q2 d).choose (q3 d) * weight (south d (q3 d)) *
      weight (east d (q2 d-q3 d)) := by
  have hc : 0 < d.card := Finset.card_pos.mpr hd
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨hr,hj,_⟩ := qm hd
  have hs := qj hr hd
  have he := ql (by omega : 0 < q2 d-q3 d) hd
  unfold weight
  rw [hn, q4]
  simp only [Finset.nonempty_iff_ne_empty.mp hd, ↓reduceIte]
  rw [qn _ n _ (by omega) (by rfl),
      qn _ n _ (by omega) (by rfl)]

end PartitionLimit

namespace PartitionLimit

open Finset

def glue (i j : ℕ) (mu nu : YoungDiagram) (hm : Fits (j-1) mu) (hn : Fits i nu) :
    YoungDiagram where
  cells := (range i ×ˢ range j) ∪
    (nu.cells.image (fun p => (p.1, p.2+j)) ∪
      mu.cells.image (fun p => (p.1+i, p.2)))
  isLowerSet := by
    intro b a hab hb
    simp only [Finset.mem_coe, mem_union, mem_image, mem_product, mem_range] at hb ⊢
    rcases hb with hb | (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact Or.inl ⟨lt_of_le_of_lt hab.1 hb.1, lt_of_le_of_lt hab.2 hb.2⟩
    · by_cases ha : a.2 < j
      · have hb := hn p hp
        exact Or.inl ⟨by have := hab.1; omega, ha⟩
      · right; left
        refine ⟨(a.1,a.2-j), ?_, ?_⟩
        · exact nu.up_left_mem hab.1 (by have := hab.2; omega) hp
        · ext <;> omega
    · by_cases ha : a.1 < i
      · have hb := hm p hp
        exact Or.inl ⟨ha, by have := hab.2; omega⟩
      · right; right
        refine ⟨(a.1-i,a.2), ?_, ?_⟩
        · exact mu.up_left_mem (by have := hab.1; omega) hab.2 hp
        · ext <;> omega

lemma qq {s : Finset (ℕ × ℕ)} {a b j : ℕ} :
    (a,b) ∈ s.image (fun p => (p.1,p.2+j)) ↔ j ≤ b ∧ (a,b-j) ∈ s := by
  simp only [mem_image]
  constructor
  · rintro ⟨⟨x,y⟩, hp, he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨by omega, by simpa⟩
  · rintro ⟨h,hp⟩
    exact ⟨(a,b-j),hp, by ext <;> omega⟩

lemma qr {s : Finset (ℕ × ℕ)} {a b i : ℕ} :
    (a,b) ∈ s.image (fun p => (p.1+i,p.2)) ↔ i ≤ a ∧ (a-i,b) ∈ s := by
  simp only [mem_image]
  constructor
  · rintro ⟨⟨x,y⟩, hp, he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨by omega, by simpa⟩
  · rintro ⟨h,hp⟩
    exact ⟨(a-i,b),hp, by ext <;> omega⟩

lemma qs {i j a b : ℕ} {mu nu : YoungDiagram}
    {hm : Fits (j-1) mu} {hn : Fits i nu} :
    (a,b) ∈ (glue i j mu nu hm hn).cells ↔
      (a < i ∧ b < j) ∨ (j ≤ b ∧ (a,b-j) ∈ nu.cells) ∨
        (i ≤ a ∧ (a-i,b) ∈ mu.cells) := by
  simp only [glue, mem_union, mem_product, mem_range, qq, qr]

lemma qt {i j : ℕ} {mu nu : YoungDiagram}
    (hm : Fits (j-1) mu) (hn : Fits i nu) : Fits (i+j) (glue i j mu nu hm hn) := by
  rintro ⟨a,b⟩ hp
  rcases qs.mp hp with ⟨ha,hb⟩ | ⟨hb,hp⟩ | ⟨ha,hp⟩
  · omega
  · have := hn (a,b-j) hp
    dsimp at this ⊢
    omega
  · have := hm (a-i,b) hp
    dsimp at this ⊢
    omega

lemma qu {i j : ℕ} {mu nu : YoungDiagram}
    (hm : Fits (j-1) mu) (hn : Fits i nu) : south (glue i j mu nu hm hn) i = mu := by
  ext p
  rcases p with ⟨a,b⟩
  rw [qh, qs]
  constructor
  · rintro (h | h | h)
    · omega
    · have := hn (a+i,b-j) h.2
      dsimp at this
      omega
    · simpa using h.2
  · intro h
    exact Or.inr (Or.inr ⟨by omega, by simpa⟩)

lemma qv {i j : ℕ} {mu nu : YoungDiagram}
    (hm : Fits (j-1) mu) (hn : Fits i nu) : east (glue i j mu nu hm hn) j = nu := by
  ext p
  rcases p with ⟨a,b⟩
  rw [qi, qs]
  constructor
  · rintro (h | h | h)
    · omega
    · simpa using h.2
    · have := hm (a-i,b+j) h.2
      dsimp at this
      omega
  · intro h
    exact Or.inr (Or.inl ⟨by omega, by simpa⟩)

lemma qw {j : ℕ} {mu nu : YoungDiagram}
    (hm : Fits (j-1) mu) (hn : Fits 0 nu) : glue 0 j mu nu hm hn = mu := by
  ext p
  rcases p with ⟨a,b⟩
  rw [qs]
  have he := qg hn
  simp [he]

def qx (N : ℕ) (d : YoungDiagram) : ℕ :=
  (d.cells.filter (fun p => p.1+p.2+2=N)).sup (fun p => p.1+1)

lemma qy {N : ℕ} {d : YoungDiagram} (hN : 0 < N) : qx N d < N := by
  have : qx N d ≤ N-1 := by
    apply Finset.sup_le
    intro p hp
    have := (Finset.mem_filter.mp hp).2
    omega
  omega

lemma qz {N : ℕ} {d : YoungDiagram} (h : 0 < qx N d) :
    (qx N d-1, N-qx N d-1) ∈ d.cells := by
  have he : (d.cells.filter (fun p => p.1+p.2+2=N)).Nonempty := by
    by_contra hc
    unfold qx at h
    rw [Finset.not_nonempty_iff_eq_empty.mp hc, Finset.sup_empty] at h
    change 0 < 0 at h
    omega
  obtain ⟨p,hp,hr⟩ := Finset.sup_mem_of_nonempty (f := fun p : ℕ × ℕ => p.1+1) he
  obtain ⟨hp,hh⟩ := Finset.mem_filter.mp hp
  change p.1+1=qx N d at hr
  have ha : qx N d-1=p.1 := by omega
  have hb : N-qx N d-1=p.2 := by omega
  simpa only [ha,hb] using hp

lemma qA {N : ℕ} {d : YoungDiagram} (hN : 0 < N) (hd : Fits N d) :
    Fits (N-qx N d-1) (south d (qx N d)) := by
  rintro ⟨a,b⟩ hp
  have hp' := qh.mp hp
  have hb := hd _ hp'
  dsimp at hb ⊢
  have hi := qy (d := d) hN
  by_contra hc
  have he : a+qx N d+b+2=N := by omega
  have hr := Finset.le_sup (s := d.cells.filter (fun p => p.1+p.2+2=N))
    (f := fun p : ℕ × ℕ => p.1+1)
    (Finset.mem_filter.mpr ⟨hp',he⟩)
  change a+qx N d+1 ≤ qx N d at hr
  omega

lemma qB {N : ℕ} {d : YoungDiagram} (hN : 0 < N) (hd : Fits N d) :
    Fits (qx N d) (east d (N-qx N d)) := by
  rintro ⟨a,b⟩ hp
  have hb := hd _ (qi.mp hp)
  have hi := qy (d := d) hN
  dsimp at hb ⊢
  omega

lemma qC {i j : ℕ} {mu nu : YoungDiagram} (hj : 0 < j)
    (hm : Fits (j-1) mu) (hn : Fits i nu) :
    qx (i+j) (glue i j mu nu hm hn) = i := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    rintro ⟨a,b⟩ hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    dsimp at he ⊢
    rcases qs.mp hp with ⟨ha,hb⟩ | ⟨hb,hp⟩ | ⟨ha,hp⟩
    · omega
    · have := hn (a,b-j) hp
      dsimp at this
      omega
    · have := hm (a-i,b) hp
      dsimp at this
      omega
  · by_cases hi : i = 0
    · omega
    · have hp : (i-1,j-1) ∈ (glue i j mu nu hm hn).cells :=
        qs.mpr (Or.inl ⟨by omega,by omega⟩)
      have hb := Finset.le_sup
        (s := (glue i j mu nu hm hn).cells.filter (fun p => p.1+p.2+2=i+j))
        (f := fun p : ℕ × ℕ => p.1+1) (Finset.mem_filter.mpr ⟨hp,by omega⟩)
      change i-1+1 ≤ qx (i+j) (glue i j mu nu hm hn) at hb
      omega

lemma qD {i j : ℕ} {mu nu : YoungDiagram} (hi : 0 < i) (hj : 0 < j)
    (hm : Fits (j-1) mu) (hn : Fits i nu) : q2 (glue i j mu nu hm hn) = i+j := by
  have hle := qa.mpr (qt hm hn)
  have hge := qb (d := glue i j mu nu hm hn)
    (qs.mpr (Or.inl ⟨(by omega : i-1 < i), (by omega : j-1 < j)⟩))
  dsimp at hge
  omega

lemma qE {i j : ℕ} {mu nu : YoungDiagram} (hi : 0 < i) (hj : 0 < j)
    (hm : Fits (j-1) mu) (hn : Fits i nu) : q3 (glue i j mu nu hm hn) = i := by
  unfold q3
  rw [qD hi hj hm hn]
  exact qC hj hm hn

lemma qF {N : ℕ} {d : YoungDiagram} (hN : 0 < N) (hd : Fits N d) :
    glue (qx N d) (N-qx N d)
      (south d (qx N d)) (east d (N-qx N d))
      (qA hN hd) (qB hN hd) = d := by
  ext p
  rcases p with ⟨a,b⟩
  rw [qs]
  have hi := qy (d := d) hN
  constructor
  · rintro (⟨ha,hb⟩ | ⟨hb,hp⟩ | ⟨ha,hp⟩)
    · have hc := qz (by omega : 0 < qx N d)
      exact d.up_left_mem (by omega) (by omega) hc
    · have hc := qi.mp hp
      simpa only [Nat.sub_add_cancel hb] using hc
    · have hc := qh.mp hp
      simpa only [Nat.sub_add_cancel ha] using hc
  · intro hp
    by_cases ha : a < qx N d
    · by_cases hb : b < N-qx N d
      · exact Or.inl ⟨ha,hb⟩
      · right; left
        refine ⟨by omega, qi.mpr ?_⟩
        simpa only [Nat.sub_add_cancel (by omega : N-qx N d ≤ b)] using hp
    · right; right
      refine ⟨by omega, qh.mpr ?_⟩
      simpa only [Nat.sub_add_cancel (by omega : qx N d ≤ a)] using hp

lemma qG {i j : ℕ} {mu nu : YoungDiagram} (hj : 0 < j)
    (hm : Fits (j-1) mu) (hn : Fits i nu) :
    weight (glue i j mu nu hm hn) = (i+j).choose i * weight mu * weight nu := by
  by_cases hi : i=0
  · subst i
    have hnu := qg hn
    rw [qw hm hn]
    simp [hnu, qo]
  · have hne : (glue i j mu nu hm hn).cells.Nonempty :=
      ⟨(0,0), qs.mpr (Or.inl ⟨by omega,hj⟩)⟩
    rw [qp hne, qD (by omega) hj hm hn, qE (by omega) hj hm hn]
    simp only [Nat.add_sub_cancel_left, qu, qv]

lemma qH {i j : ℕ} {mu nu : YoungDiagram}
    (hm : Fits (j-1) mu) (hn : Fits i nu) :
    (glue i j mu nu hm hn).card = i*j + nu.card + mu.card := by
  classical
  have hr : Disjoint (range i ×ˢ range j)
      (nu.cells.image (fun p => (p.1,p.2+j))) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ hp hq
    have hb := (qq.mp hq).1
    simp only [mem_product,mem_range] at hp
    omega
  have hb : Disjoint (range i ×ˢ range j)
      (mu.cells.image (fun p => (p.1+i,p.2))) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ hp hq
    have ha := (qr.mp hq).1
    simp only [mem_product,mem_range] at hp
    omega
  have hrb : Disjoint (nu.cells.image (fun p => (p.1,p.2+j)))
      (mu.cells.image (fun p => (p.1+i,p.2))) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ hp hq
    have ha := (qr.mp hq).1
    have hh := hn _ (qq.mp hp).2
    dsimp at hh
    omega
  have hir : Function.Injective (fun p : ℕ × ℕ => (p.1,p.2+j)) := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    ext <;> dsimp at h1 h2 ⊢ <;> omega
  have hib : Function.Injective (fun p : ℕ × ℕ => (p.1+i,p.2)) := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    ext <;> dsimp at h1 h2 ⊢ <;> omega
  change ((range i ×ˢ range j) ∪ (_ ∪ _)).card = _
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hr,hb⟩),
    Finset.card_union_of_disjoint hrb, Finset.card_product,
    Finset.card_range, Finset.card_range,
    Finset.card_image_of_injective _ hir, Finset.card_image_of_injective _ hib]
  simp only [YoungDiagram.card]
  omega

end PartitionLimit

namespace PartitionLimit

open Finset Polynomial

lemma qI (n : ℕ) : triangle (n+1) = triangle n + n := by
  simp only [triangle, ← Nat.choose_two_right]
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  exact Nat.add_comm _ _

lemma qJ (i j : ℕ) : triangle (i+j) = triangle i + triangle j + i*j := by
  induction j with
  | zero => simp [triangle]
  | succ j ih =>
    rw [← Nat.add_assoc, qI, ih, qI]
    ring

lemma qK (i j : ℕ) (hj : 0 < j) :
    triangle (i+j) = i*j + triangle i + triangle (j-1) + (j-1) := by
  have h := qI (j-1)
  rw [Nat.sub_add_cancel hj] at h
  rw [qJ, h]
  omega

lemma qL {N : ℕ} {d : YoungDiagram} (hd : Fits N d) : d.card ≤ triangle N := by
  induction N using Nat.strong_induction_on generalizing d with
  | h N ih =>
    by_cases hN : N=0
    · subst N
      rw [qg hd]
      simp [YoungDiagram.card,triangle]
    · have hpos : 0 < N := by omega
      have hi := qy (d := d) hpos
      have hm := ih (N-qx N d-1) (by omega) (qA hpos hd)
      have hn := ih (qx N d) hi (qB hpos hd)
      have hc := qH (qA hpos hd) (qB hpos hd)
      rw [qF hpos hd] at hc
      have ht := qK (qx N d) (N-qx N d) (by omega)
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hi)] at ht
      omega

abbrev qM (N : ℕ) := ↥(q1 N)

abbrev qN (N : ℕ) := Σ i : Fin N, qM (N-i.val-1) × qM i.val

def qO (N : ℕ) (p : qN N) : qM N :=
  ⟨glue p.1.val (N-p.1.val) p.2.1.val p.2.2.val
      (q9.mp p.2.1.property) (q9.mp p.2.2.property),
    q9.mpr (by
      have h := qt (q9.mp p.2.1.property) (q9.mp p.2.2.property)
      simpa only [Nat.add_sub_cancel' (Nat.le_of_lt p.1.isLt)] using h)⟩

lemma qP (N : ℕ) : Function.Injective (qO N) := by
  rintro ⟨i,mu,nu⟩ ⟨j,mu',nu'⟩ h
  have hd := congrArg Subtype.val h
  change glue i.val (N-i.val) mu.val nu.val
      (q9.mp mu.property) (q9.mp nu.property) =
    glue j.val (N-j.val) mu'.val nu'.val
      (q9.mp mu'.property) (q9.mp nu'.property) at hd
  have hi : i=j := by
    have he := congrArg (qx N) hd
    have hi' := qC (by omega : 0 < N-i.val)
      (q9.mp mu.property) (q9.mp nu.property)
    have hj' := qC (by omega : 0 < N-j.val)
      (q9.mp mu'.property) (q9.mp nu'.property)
    simp only [Nat.add_sub_cancel' (Nat.le_of_lt i.isLt)] at hi'
    simp only [Nat.add_sub_cancel' (Nat.le_of_lt j.isLt)] at hj'
    rw [hi',hj'] at he
    exact Fin.ext he
  subst j
  have hm := congrArg (fun d => south d i.val) hd
  have hn := congrArg (fun d => east d (N-i.val)) hd
  simp only [qu] at hm
  simp only [qv] at hn
  have hm' : mu=mu' := Subtype.ext hm
  have hn' : nu=nu' := Subtype.ext hn
  subst mu'
  subst nu'
  rfl

lemma qQ {N : ℕ} (hN : 0 < N) : Function.Surjective (qO N) := by
  intro d
  have hd := q9.mp d.property
  let i : Fin N := ⟨qx N d.val, qy hN⟩
  let mu : qM (N-i.val-1) := ⟨south d.val i.val, q9.mpr (qA hN hd)⟩
  let nu : qM i.val := ⟨east d.val (N-i.val), q9.mpr (qB hN hd)⟩
  refine ⟨⟨i,mu,nu⟩, Subtype.ext ?_⟩
  exact qF hN hd

def qR {N : ℕ} (hN : 0 < N) : qN N ≃ qM N :=
  Equiv.ofBijective (qO N) ⟨qP N, qQ hN⟩

def qS (N : ℕ) (d : YoungDiagram) : Polynomial ℚ :=
  monomial (triangle N-d.card) (weight d : ℚ)

def qT (N : ℕ) : Polynomial ℚ := ∑ d : qM N, qS N d.val

lemma qU {i j : ℕ} {mu nu : YoungDiagram} (hj : 0 < j)
    (hm : Fits (j-1) mu) (hn : Fits i nu) :
    qS (i+j) (glue i j mu nu hm hn) =
      C ((i+j).choose i : ℚ) * X^(j-1) * qS (j-1) mu * qS i nu := by
  have hmc := qL hm
  have hnc := qL hn
  have he : triangle (i+j)-(i*j+nu.card+mu.card) =
      (j-1)+(triangle (j-1)-mu.card)+(triangle i-nu.card) := by
    have := qK i j hj
    omega
  simp only [qS, qH, qG hj, Nat.cast_mul, he]
  rw [C_mul_X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial]

lemma qV {N : ℕ} (hN : 0 < N) :
    qT N = ∑ i : Fin N, C (N.choose i.val : ℚ) * X^(N-i.val-1) *
      qT (N-i.val-1) * qT i.val := by
  classical
  unfold qT
  rw [← (qR hN).sum_comp (fun d => qS N d.val)]
  change (∑ p : qN N, qS N (qO N p).val) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  calc
    (∑ mu : qM (N-i.val-1), ∑ nu : qM i.val,
        qS N (qO N ⟨i,mu,nu⟩).val) =
      ∑ mu : qM (N-i.val-1), ∑ nu : qM i.val,
        C (N.choose i.val : ℚ) * X^(N-i.val-1) *
          qS (N-i.val-1) mu.val * qS i.val nu.val := by
      apply Finset.sum_congr rfl
      intro mu _
      apply Finset.sum_congr rfl
      intro nu _
      have h := qU (by omega : 0 < N-i.val)
        (q9.mp mu.property) (q9.mp nu.property)
      simpa only [qO, Nat.add_sub_cancel' (Nat.le_of_lt i.isLt)] using h
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]

lemma qW : q1 0 = {⊥} := by
  classical
  ext d
  rw [q9,Finset.mem_singleton]
  constructor
  · exact qg
  · rintro rfl
    intro p hp
    simp at hp

lemma qX : qT 0 = 1 := by
  rw [qT, Finset.sum_coe_sort, qW, Finset.sum_singleton]
  simp [qS, triangle, YoungDiagram.card, qo]

lemma qY {N k : ℕ} (hNk : k+1 ≤ N) :
    (qT N).coeff (triangle N-k) = (q5 k : ℚ) := by
  classical
  have hk : k ≤ triangle N := by
    cases N with
    | zero => omega
    | succ N => rw [qI]; omega
  have hsets : (q1 N).filter (fun d => d.card=k) =
      (q1 (k+1)).filter (fun d => d.card=k) := by
    ext d
    simp only [Finset.mem_filter,q9]
    constructor
    · rintro ⟨_,hc⟩
      exact ⟨by simpa only [hc] using qe d,hc⟩
    · rintro ⟨hd,hc⟩
      exact ⟨qf hd hNk,hc⟩
  rw [qT, Finset.sum_coe_sort, finsetSum_coeff]
  have hsum : (∑ d ∈ q1 N, (qS N d).coeff (triangle N-k)) =
      ∑ d ∈ q1 N, if d.card=k then (weight d : ℚ) else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    have hc := qL (q9.mp hd)
    by_cases he : d.card=k
    · simp [qS,he]
    · have hne : triangle N-d.card ≠ triangle N-k := by omega
      simp [qS,coeff_monomial,he,hne]
  rw [hsum, ← Finset.sum_filter, hsets]
  simp only [q5,Nat.cast_sum]

end PartitionLimit

namespace PartitionLimit

open Finset Polynomial

def qZ (n : ℕ) (f : PowerSeries (Polynomial ℚ)) : Polynomial ℚ :=
  C (n.factorial : ℚ) * PowerSeries.coeff n f

def z0 (a : ℕ → Polynomial ℚ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => C ((n.factorial : ℚ)⁻¹) * a n

lemma z1 (a : ℕ → Polynomial ℚ) (n : ℕ) : qZ n (z0 a) = a n := by
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [qZ,z0,PowerSeries.coeff_mk,← mul_assoc,← map_mul,
    mul_inv_cancel₀ hn,map_one,one_mul]

lemma z2 {f g : PowerSeries (Polynomial ℚ)} (h : ∀ n, qZ n f = qZ n g) :
    f=g := by
  apply PowerSeries.ext
  intro n
  apply mul_left_cancel₀ (a := C (n.factorial : ℚ))
  · simpa using Nat.factorial_ne_zero n
  · exact h n

lemma z3 (n : ℕ) (f g : PowerSeries (Polynomial ℚ)) :
    qZ n (f+g) = qZ n f + qZ n g := by
  simp [qZ,mul_add]

lemma z4 : qZ 0 (1 : PowerSeries (Polynomial ℚ)) = 1 := by
  simp [qZ]

lemma z5 (n : ℕ) : qZ (n+1) (1 : PowerSeries (Polynomial ℚ)) = 0 := by
  simp [qZ,PowerSeries.coeff_one]

lemma z6 (n : ℕ) (f g : PowerSeries (Polynomial ℚ)) :
    qZ n (f*g) = ∑ i : Fin (n+1), C (n.choose i.val : ℚ) *
      qZ i.val f * qZ (n-i.val) g := by
  rw [qZ,PowerSeries.coeff_mul,Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hc : (n.factorial : ℚ) =
      (n.choose i.val : ℚ) * (i.val.factorial : ℚ) * ((n-i.val).factorial : ℚ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial (n-i.val) i.val
    rw [Nat.sub_add_cancel (by omega : i.val ≤ n)] at h
    exact_mod_cast h.symm.trans (by ring)
  simp only [qZ,hc,map_mul]
  ring

lemma z7 (n : ℕ) (f : PowerSeries (Polynomial ℚ)) :
    qZ n (PowerSeries.derivative (Polynomial ℚ) f) = qZ (n+1) f := by
  simp only [qZ,PowerSeries.coeff_derivative,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,map_mul,map_add,map_natCast,map_one]
  ring

lemma z8 (n : ℕ) (f : PowerSeries (Polynomial ℚ)) :
    qZ n (PowerSeries.rescale X f) = X^n * qZ n f := by
  simp only [qZ,PowerSeries.coeff_rescale]
  ring

def z9 : PowerSeries (Polynomial ℚ) := z0 qT

def za : PowerSeries (Polynomial ℚ) :=
  z0 fun n => if n=0 then 0 else X^(n-1) * qT (n-1)

lemma zb (n : ℕ) : qZ n z9 = qT n := z1 _ _

lemma zc : qZ 0 za = 0 := by
  simp [za,z1]

lemma zd (n : ℕ) : qZ (n+1) za = X^n * qT n := by
  simp [za,z1]

lemma ze : PowerSeries.derivative (Polynomial ℚ) za =
    PowerSeries.rescale X z9 := by
  apply z2
  intro n
  rw [z7,zd,z8,zb]

lemma zf : z9 = 1 + z9 * za := by
  apply z2
  intro n
  cases n with
  | zero => simp [z3,z4,z6,zb,
      zc,qX]
  | succ n =>
    rw [zb,z3,z5,zero_add,z6,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.sub_self,zc,mul_zero,add_zero]
    rw [qV (by omega : 0 < n+1)]
    apply Finset.sum_congr rfl
    intro i _
    have he : n+1-i.val = (n-i.val)+1 := by omega
    rw [zb,he,zd]
    simp only [Nat.add_sub_cancel]
    ring

lemma zg : PowerSeries.derivative (Polynomial ℚ) z9 =
    z9 * (z9 * PowerSeries.rescale X z9) := by
  have hd := congrArg (PowerSeries.derivative (Polynomial ℚ)) zf
  simp only [map_add,PowerSeries.derivative_one,zero_add,Derivation.leibniz,
    smul_eq_mul,ze] at hd
  have hi : z9 * (1-za) = 1 := by
    linear_combination zf
  have he : PowerSeries.derivative (Polynomial ℚ) z9 * (1-za) =
      z9 * PowerSeries.rescale X z9 := by
    linear_combination hd
  calc
    _ = (z9 * (1-za)) *
        PowerSeries.derivative (Polynomial ℚ) z9 := by rw [hi,one_mul]
    _ = z9 * (PowerSeries.derivative (Polynomial ℚ) z9 *
        (1-za)) := by ring
    _ = _ := by rw [he]

lemma zh (n : ℕ) :
    qT (n+1) =
      ∑ i : Fin (n+1), ∑ j : Fin (n+1-i.val),
        C ((n.choose i.val * (n-i.val).choose j.val : ℕ) : ℚ) *
          qT i.val * qT j.val *
            (X^(n-i.val-j.val) * qT (n-i.val-j.val)) := by
  have h := congrArg (qZ n) zg
  rw [z7,zb,z6] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [zb,z6,Finset.mul_sum]
  have hi : n-i.val+1 = n+1-i.val := by omega
  rw [hi]
  apply Finset.sum_congr rfl
  intro j _
  rw [zb,z8,zb]
  simp only [Nat.cast_mul,map_mul]
  ring

lemma zi (n : ℕ) : q6 n = qT n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [q6] using qX.symm
    | succ n =>
      rw [q6,zh]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [ih i.val (by omega),ih j.val (by omega),ih (n-i.val-j.val) (by omega)]

theorem zj (k N : ℕ) (hNk : k+1 ≤ N) :
    (q6 N).coeff (triangle N-k) = (q5 k : ℚ) := by
  rw [zi]
  exact qY hNk

theorem zk (k : ℕ) : q7 k = (q5 k : ℚ) :=
  zj k (k+1) le_rfl

end PartitionLimit

namespace PartitionLimit

open Finset Polynomial OMA.S_oeis_a232434

lemma zl (n : ℕ) : (rows n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rows,List.length_append,List.length_singleton,ih]

lemma zm (n i : ℕ) (hi : i ≤ n) :
    Polynomial.map (Nat.castRingHom ℚ) ((rows n).getD i 0) = q6 i := by
  induction n generalizing i with
  | zero =>
    have he : i=0 := by omega
    subst i
    simp [rows,q6]
  | succ n ih =>
    by_cases hin : i ≤ n
    · rw [rows,List.getD_append _ _ _ _ (by rw [zl]; omega)]
      exact ih i hin
    · have he : i=n+1 := by omega
      subst i
      rw [rows,List.getD_append_right _ _ _ _ (by rw [zl]),zl]
      simp only [Nat.sub_self,List.getD_cons_zero]
      rw [q6]
      simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,
        Polynomial.map_natCast,Polynomial.map_X]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih i (by omega),ih j (by omega),ih (n-i-j) (by omega)]
      simp

lemma P_map (n : ℕ) : Polynomial.map (Nat.castRingHom ℚ) (P n) = q6 n :=
  zm n n le_rfl

lemma zn (k N : ℕ) (hNk : k+1 ≤ N) :
    (P N).coeff (triangle N-k) = q5 k := by
  have h := zj k N hNk
  rw [← P_map,Polynomial.coeff_map] at h
  change ((P N).coeff (triangle N-k) : ℚ) = (q5 k : ℚ) at h
  exact_mod_cast h

end PartitionLimit

namespace PartitionLimit

open Finset OMA.S_oeis_a232434

lemma zo {l : List ℕ} (hl : l.SortedGE) (a b : ℕ) :
    (a,b) ∈ (YoungDiagram.ofRowLens l hl).cells ↔ b < l.getD a 0 := by
  change (a,b) ∈ YoungDiagram.ofRowLens l hl ↔ _
  rw [YoungDiagram.mem_ofRowLens]
  by_cases ha : a < l.length
  · simp only [ha,List.getD_eq_getElem l 0 ha,exists_true_left]
  · simp [ha]

lemma zp {d : YoungDiagram} (a b : ℕ) :
    (a,b) ∈ d.cells ↔ b < d.rowLens.getD a 0 := by
  have h := zo d.rowLens_sorted a b
  rwa [YoungDiagram.ofRowLens_to_rowLens_eq_self] at h

lemma zq {d : YoungDiagram} (hd : d.cells.Nonempty) : d.rowLens ≠ [] := by
  intro he
  have h := (zp 0 0).mp (qc hd)
  simp [he] at h

lemma zr {l : List ℕ} (hl : l.SortedGE) (i : ℕ) :
    (l.filter (fun x => 0 < x)).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    have ht : l.SortedGE := (List.pairwise_cons.mp hl.pairwise).2.sortedGE
    by_cases ha : 0 < a
    · cases i with
      | zero => simp [ha]
      | succ i => simpa [ha] using ih ht i
    · have ha0 : a=0 := by omega
      subst a
      have hz : ∀ x ∈ l, x=0 := by
        intro x hx
        have := (List.pairwise_cons.mp hl.pairwise).1 x hx
        omega
      have hf : l.filter (fun x => 0 < x) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simp [hz x hx]
      have hg : ∀ i, l.getD i 0 = 0 := by
        intro i
        by_cases hi : i < l.length
        · rw [List.getD_eq_getElem l 0 hi]
          exact hz _ (List.getElem_mem hi)
        · exact List.getD_eq_default _ _ (by omega)
      cases i with
      | zero => simp [hf]
      | succ i =>
        simp only [List.filter_cons,hf,List.getD_cons_succ]
        exact (hg i).symm

lemma zs (d : YoungDiagram) (r : ℕ) :
    (south d r).rowLens = d.rowLens.drop r := by
  have hs : (d.rowLens.drop r).SortedGE := d.rowLens_sorted.pairwise.drop.sortedGE
  have hp : ∀ x ∈ d.rowLens.drop r, 0 < x :=
    fun x hx => d.pos_of_mem_rowLens x (List.mem_of_mem_drop hx)
  have he : YoungDiagram.ofRowLens (d.rowLens.drop r) hs = south d r := by
    ext p
    rcases p with ⟨a,b⟩
    rw [zo,qh,zp]
    simp [List.getD_eq_getElem?_getD,List.getElem?_drop,Nat.add_comm]
  rw [← he,YoungDiagram.rowLens_ofRowLens_eq_self hp]

lemma zt (d : YoungDiagram) (r : ℕ) :
    (east d r).rowLens = (d.rowLens.map (fun p => p-r)).filter (fun p => 0 < p) := by
  let l := d.rowLens.map (fun p => p-r)
  have hs : l.SortedGE := by
    apply List.Pairwise.sortedGE
    apply d.rowLens_sorted.pairwise.map
    intro a b hab
    exact Nat.sub_le_sub_right hab r
  have hf : (l.filter (fun p => 0 < p)).SortedGE := (hs.pairwise.filter _).sortedGE
  have hp : ∀ x ∈ l.filter (fun p => 0 < p), 0 < x := by
    intro x hx
    simpa using (List.mem_filter.mp hx).2
  have he : YoungDiagram.ofRowLens (l.filter (fun p => 0 < p)) hf = east d r := by
    ext p
    rcases p with ⟨a,b⟩
    rw [zo,zr hs,qi,zp]
    have hg : l.getD a 0 = d.rowLens.getD a 0-r := by
      simpa only [l,Nat.zero_sub] using (List.getD_map d.rowLens 0 (n := a) (fun p => p-r))
    rw [hg]
    omega
  rw [← he,YoungDiagram.rowLens_ofRowLens_eq_self hp]

lemma zu (l : List ℕ) : (YoungDiagram.cellsOfRowLens l).card = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [YoungDiagram.cellsOfRowLens,Finset.card_union_of_disjoint]
    · simp [ih]
    · apply Finset.disjoint_left.mpr
      intro p hp hq
      simp only [Finset.mem_product,Finset.mem_singleton,Finset.mem_range] at hp
      obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hq
      have hh := congrArg Prod.fst he
      change q.1+1=p.1 at hh
      omega

lemma zv (d : YoungDiagram) : d.rowLens.sum = d.card := by
  have h := zu d.rowLens
  change (YoungDiagram.ofRowLens d.rowLens d.rowLens_sorted).card = d.rowLens.sum at h
  rw [YoungDiagram.ofRowLens_to_rowLens_eq_self] at h
  exact h.symm

end PartitionLimit

namespace PartitionLimit

open Finset OMA.S_oeis_a232434

lemma zw (d : YoungDiagram) {a : ℕ} (ha : a < d.rowLens.length) :
    0 < d.rowLens.getD a 0 := by
  rw [List.getD_eq_getElem _ _ ha]
  exact d.pos_of_mem_rowLens _ (List.getElem_mem ha)

lemma zx {d : YoungDiagram} {a b : ℕ} (hp : (a,b) ∈ d.cells) :
    a < d.rowLens.length := by
  have hb := (zp a b).mp hp
  by_contra ha
  rw [List.getD_eq_default _ _ (by omega)] at hb
  omega

lemma zy (d : YoungDiagram) {a : ℕ} (ha : a < d.rowLens.length) :
    (a,d.rowLens.getD a 0-1) ∈ d.cells := by
  apply (zp _ _).mpr
  have := zw d ha
  omega

lemma zz (d : YoungDiagram) : maxScore d.rowLens = q2 d := by
  apply le_antisymm
  · unfold maxScore
    apply Finset.sup_le
    intro i hi
    obtain ⟨hi1,hil⟩ := Finset.mem_Icc.mp hi
    have ha : i-1 < d.rowLens.length := by omega
    have hp := zy d ha
    have hb := qb hp
    have hc := zw d ha
    unfold score
    omega
  · unfold q2
    apply Finset.sup_le
    rintro ⟨a,b⟩ hp
    have ha := zx hp
    have hb := (zp a b).mp hp
    have hs : score d.rowLens (a+1) ≤ maxScore d.rowLens :=
      Finset.le_sup (f := score d.rowLens) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    simp only [score,Nat.add_sub_cancel] at hs
    omega

lemma zA (d : YoungDiagram) : bi d.rowLens = q3 d := by
  apply le_antisymm
  · unfold bi
    apply Finset.sup_le
    intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi1,hil⟩ := Finset.mem_Icc.mp hi
    have ha : i-1 < d.rowLens.length := by omega
    have hp := zy d ha
    have hc := zw d ha
    rw [zz] at he
    unfold score at he
    have hm : (i-1,d.rowLens.getD (i-1) 0-1) ∈
        d.cells.filter (fun p => p.1+p.2+2=q2 d) := by
      exact Finset.mem_filter.mpr ⟨hp,by omega⟩
    have hs := Finset.le_sup (f := fun p : ℕ × ℕ => p.1+1) hm
    change i-1+1 ≤ q3 d at hs
    change i ≤ q3 d
    omega
  · unfold q3
    apply Finset.sup_le
    rintro ⟨a,b⟩ hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    have ha := zx hp
    have hb := (zp a b).mp hp
    have hm : a+1 ∈ Finset.Icc 1 d.rowLens.length := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hs : score d.rowLens (a+1) ≤ maxScore d.rowLens :=
      Finset.le_sup (f := score d.rowLens) hm
    have hscore : score d.rowLens (a+1)=maxScore d.rowLens := by
      rw [zz] at hs ⊢
      simp only [score,Nat.add_sub_cancel] at hs ⊢
      change a+b+2=q2 d at he
      omega
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hm,hscore⟩)

lemma zB {d : YoungDiagram} (hd : d.cells.Nonempty) :
    bj d.rowLens = q2 d-q3 d := by
  obtain ⟨hi,hih,hcell⟩ := qm hd
  have ha := zx hcell
  have hb := (zp _ _).mp hcell
  have hend := qb (zy d ha)
  have hc := zw d ha
  rw [bj,zA]
  omega

lemma zC : (⊥ : YoungDiagram).rowLens = [] := by
  have h := zv (⊥ : YoungDiagram)
  have hs : (⊥ : YoungDiagram).rowLens.sum = 0 := by simpa [YoungDiagram.card] using h
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  have hp := YoungDiagram.pos_of_mem_rowLens (⊥ : YoungDiagram) x hx
  have he := List.sum_eq_zero_iff.mp hs x hx
  omega

lemma zD (fuel : ℕ) (d : YoungDiagram) (hcard : d.card ≤ fuel) :
    fF fuel d.rowLens = q4 fuel d := by
  induction fuel generalizing d with
  | zero =>
    have hd : d.cells=∅ := Finset.card_eq_zero.mp (by change d.card=0; omega)
    have he : d=⊥ := YoungDiagram.ext hd
    subst d
    simp [fF,q4]
  | succ fuel ih =>
    by_cases hd : d.cells=∅
    · have he : d=⊥ := YoungDiagram.ext hd
      subst d
      simp [fF,q4,zC]
    · have hne := Finset.nonempty_iff_ne_empty.mpr hd
      have hl := zq hne
      obtain ⟨hr,hc,_⟩ := qm hne
      have hm := qj hr hne
      have hn := ql (by omega : 0 < q2 d-q3 d) hne
      rw [fF,if_neg hl,q4,if_neg hd,zA,zB hne,
        ← zs,← zt,ih _ (by omega),ih _ (by omega)]
      rw [Nat.add_sub_cancel' (by omega : q3 d ≤ q2 d),
        Nat.choose_symm (by omega : q3 d ≤ q2 d)]

lemma zE (d : YoungDiagram) : f d.rowLens = weight d := by
  rw [f,zv]
  exact zD d.card d le_rfl

end PartitionLimit

namespace PartitionLimit

open Finset OMA.S_oeis_a232434

abbrev zF (k : ℕ) := ↥((q1 (k+1)).filter (fun d => d.card=k))

def zG {k : ℕ} (p : Nat.Partition k) : zF k := by
  let l := p.parts.sort (· ≥ ·)
  have hs : l.SortedGE := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
  have hc : (YoungDiagram.ofRowLens l hs).card = k := by
    change (YoungDiagram.cellsOfRowLens l).card = k
    rw [zu]
    have h := congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≥ ·))
    simpa only [Multiset.sum_coe,p.parts_sum] using h
  refine ⟨YoungDiagram.ofRowLens l hs,Finset.mem_filter.mpr ⟨?_,hc⟩⟩
  apply q9.mpr
  rw [← hc]
  exact qe _

lemma zH {k : ℕ} (p : Nat.Partition k) :
    (zG p).val.rowLens = p.parts.sort (· ≥ ·) := by
  exact YoungDiagram.rowLens_ofRowLens_eq_self
    (w := p.parts.sort (· ≥ ·))
    (hw := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE)
    (fun x hx => p.parts_pos (by simpa using hx))

lemma zI (k : ℕ) : Function.Injective (@zG k) := by
  intro p q h
  have hr := congrArg (fun d : zF k => d.val.rowLens) h
  rw [zH,zH] at hr
  have he := congrArg (fun l : List ℕ => (l : Multiset ℕ)) hr
  simp only [Multiset.sort_eq] at he
  exact Nat.Partition.ext he

lemma zJ (k : ℕ) : Function.Surjective (@zG k) := by
  intro d
  have hc : d.val.card=k := (Finset.mem_filter.mp d.property).2
  let p : Nat.Partition k :=
    ⟨d.val.rowLens,fun hx => d.val.pos_of_mem_rowLens _ hx,by simpa [zv] using hc⟩
  refine ⟨p,Subtype.ext ?_⟩
  have hs : p.parts.sort (· ≥ ·) = d.val.rowLens := by
    change (d.val.rowLens : Multiset ℕ).sort (· ≥ ·) = d.val.rowLens
    rw [Multiset.coe_sort,List.mergeSort_eq_self _ d.val.rowLens_sorted.pairwise]
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  exact (zH p).trans hs

def zK (k : ℕ) : Nat.Partition k ≃ zF k :=
  Equiv.ofBijective zG ⟨zI k,zJ k⟩

end PartitionLimit

namespace PartitionLimit

open Finset OMA.S_oeis_a232434

lemma zL (k : ℕ) :
    q5 k = ∑ p : Nat.Partition k, f (p.parts.sort (· ≥ ·)) := by
  unfold q5
  rw [← Finset.sum_coe_sort,
    ← (zK k).sum_comp (fun d => weight d.val)]
  apply Finset.sum_congr rfl
  intro p _
  change weight (zG p).val = _
  rw [← zE,zH]

end PartitionLimit

theorem OMA.solution : type_of% @OMA.S_oeis_a232434.main := by
  intro m
  apply Filter.eventually_atTop.mpr
  refine ⟨m+1,fun n hn => ?_⟩
  exact (PartitionLimit.zn m n hn).trans (PartitionLimit.zL m)

end
