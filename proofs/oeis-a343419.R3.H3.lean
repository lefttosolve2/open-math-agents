import OMAReductions.R_oeis_a343419_R3

-- Credit: @DoyeonKim3604
-- The outer decomposition and the Frobenius comparison are due to
-- brennanmceachran, LTS notes 2396973 and 2396976.
-- Source: https://lefttosolve.com/api/desk/board?problem=oeis-a343419&since=2396972
-- Basic gap lemmas reused from this batch's R3.H1.
noncomputable section
open scoped Classical
namespace Outer343419
open OMA.S_oeis_a343419

def family (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Ico 1 n).powerset.filter fun S : Finset ℕ => ∀ x ∈ S, ∀ y ∈ S, x+y<n → x+y∈S)

variable {n k : ℕ} {D : Finset ℤ} {S : Finset ℕ}
def Rise (p : Equiv.Perm (Fin n)) (d : ℕ) : Prop :=
  ∀ i j : Fin n, j.val = i.val + d → p i < p j
def Fall (p : Equiv.Perm (Fin n)) (d : ℕ) : Prop :=
  ∀ i j : Fin n, j.val = i.val + d → p j < p i

private theorem orderRanks (w : Fin n → ℕ) :
    ∃ p : Equiv.Perm (Fin n), ∀ i j, w i < w j → p i < p j := by
  let val (i : Fin n) := w i * n + i.val
  have mono (i j : Fin n) (h : w i < w j) : val i < val j := by
    have hx := Nat.mul_le_mul_right n (show w i + 1 ≤ w j from h)
    rw [Nat.add_mul, one_mul] at hx
    unfold val
    omega
  have inj : Function.Injective val := by
    intro i j he
    have h : w i = w j := le_antisymm
      (le_of_not_gt (fun h => (mono j i h).ne he.symm))
      (le_of_not_gt (fun h => (mono i j h).ne he))
    unfold val at he
    rw [h] at he
    exact Fin.ext (by omega)
  let D (i : Fin n) := Finset.univ.filter (fun j => val j < val i)
  have l (i : Fin n) : (D i).card < n := by
    have h : D i ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _, fun h => ?_⟩
      have hx := h (Finset.mem_univ i)
      simp [D] at hx
    simpa using Finset.card_lt_card h
  let f (i : Fin n) : Fin n := ⟨(D i).card,l i⟩
  have lt (i j : Fin n) (h : val i < val j) : f i < f j := by
    change (D i).card < (D j).card
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hx).2 h⟩
    · intro a
      have hx := a (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
      simp [D] at hx
  have hf : Function.Injective f := by
    intro i j h
    exact inj (le_antisymm (le_of_not_gt (fun a => (lt j i a).ne h.symm))
      (le_of_not_gt (fun a => (lt i j a).ne h)))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩),
    fun i j h => lt i j (mono i j h)⟩

private lemma noPos {d : ℕ} (_hd : 0 < d) (p : Equiv.Perm (Fin n)) :
    (d : ℤ) ∉ diffSet n p.symm ↔ Rise p d := by
  constructor
  · intro h i j he
    by_contra! hle
    apply h
    refine Finset.mem_image.mpr ⟨(p j,p i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩,?_⟩
    simp only [Equiv.symm_apply_apply]
    omega
  · intro h hmem
    obtain ⟨⟨x,y⟩,hu,he⟩ := Finset.mem_image.mp hmem
    have le : x ≤ y := (Finset.mem_filter.mp hu).2
    change ((p.symm x).val : ℤ) - (p.symm y).val = d at he
    have := h (p.symm y) (p.symm x) (by omega)
    rw [p.apply_symm_apply,p.apply_symm_apply] at this
    exact (not_lt_of_ge le) this

private lemma noNeg {d : ℕ} (_hd : 0 < d) (p : Equiv.Perm (Fin n)) :
    -(d : ℤ) ∉ diffSet n p.symm ↔ Fall p d := by
  constructor
  · intro h i j he
    by_contra! hle
    apply h
    refine Finset.mem_image.mpr ⟨(p i,p j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩,?_⟩
    simp only [Equiv.symm_apply_apply]
    omega
  · intro h hmem
    obtain ⟨⟨x,y⟩,hu,he⟩ := Finset.mem_image.mp hmem
    have le : x ≤ y := (Finset.mem_filter.mp hu).2
    change ((p.symm x).val : ℤ) - (p.symm y).val = -(d : ℤ) at he
    have := h (p.symm x) (p.symm y) (by omega)
    rw [p.apply_symm_apply,p.apply_symm_apply] at this
    exact (not_lt_of_ge le) this


def world (n : ℕ) := (Finset.univ : Finset (Equiv.Perm (Fin n))).image (diffSet n)
def code (n : ℕ) (D : Finset ℤ) : Finset ℕ := (Finset.Ico 1 n).filter fun d : ℕ => (d:ℤ) ∉ D
def neg (D : Finset ℤ) := D.image Int.neg
def good (n k : ℕ) := (world n).filter fun D =>
  (∀ d : ℕ, 0 < d → d ≤ k → -(d:ℤ) ∈ D) ∧ (code n D).Nonempty

def bdry (n k : ℕ) := (world n).filter fun D =>
  ¬ ∃ x : ℕ × ℕ, x ∈ Finset.Icc 1 k ×ˢ Finset.Icc 1 k ∧ x.1 ≠ x.2 ∧
      (x.1:ℤ) ∉ D ∧ -(x.2:ℤ) ∉ D ∧
      (∀ d : ℕ, 0 < d → d < x.1 → (d:ℤ) ∈ D) ∧
      (∀ d : ℕ, 0 < d → d < x.2 → -(d:ℤ) ∈ D)

@[simp] lemma mem_neg (d : ℤ) : d ∈ neg D ↔ -d ∈ D := by
  change d ∈ D.image (fun z : ℤ => -z) ↔ _
  simp [neg_eq_iff_eq_neg]
@[simp] lemma neg_neg_set (S : Finset ℤ) : neg (neg S) = S := by ext; simp
lemma mem_world : D ∈ world n ↔ ∃ p : Equiv.Perm (Fin n), D = diffSet n p.symm := by
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨p.symm,rfl⟩
  · rintro ⟨p,rfl⟩
    exact Finset.mem_image.mpr ⟨p.symm,Finset.mem_univ _,rfl⟩
lemma world_neg (h : D ∈ world n) : neg D ∈ world n := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
  let q : Equiv.Perm (Fin n) := Fin.revPerm.trans p
  refine Finset.mem_image.mpr ⟨q,Finset.mem_univ _,?_⟩
  ext z
  rw [mem_neg]
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩,hx,e⟩ := Finset.mem_image.mp hz
    have l : x ≤ y := (Finset.mem_filter.mp hx).2
    refine Finset.mem_image.mpr ⟨(y.rev,x.rev),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Fin.rev_le_rev.mpr l⟩,?_⟩
    change ((p x.rev).val:ℤ)-(p y.rev).val = z at e
    change ((p y.rev).val:ℤ)-(p x.rev).val = -z
    omega
  · intro hz
    obtain ⟨⟨x,y⟩,hx,e⟩ := Finset.mem_image.mp hz
    have l : x ≤ y := (Finset.mem_filter.mp hx).2
    refine Finset.mem_image.mpr ⟨(y.rev,x.rev),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Fin.rev_le_rev.mpr l⟩,?_⟩
    change ((p x).val:ℤ)-(p y).val = -z at e
    change ((p y.rev.rev).val:ℤ)-(p x.rev.rev).val = z
    simp only [Fin.rev_rev]; omega

lemma nonempty_gap (hn : 1 ≤ n) (hd : D ∈ world n) :
    (0:ℤ) ∈ D ∧ ∀ d : ℕ, 0 < d → d < n → (d:ℤ) ∈ D ∨ -(d:ℤ) ∈ D := by
  obtain ⟨p,rfl⟩ := mem_world.mp hd
  let i : Fin n := ⟨0,hn⟩
  constructor
  · exact Finset.mem_image.mpr ⟨(i,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩,sub_self _⟩
  · intro d h l
    by_contra! bad
    let j : Fin n := ⟨d,l⟩
    exact (lt_asymm ((noPos h p).mp bad.1 i j (by simp [i,j]))
      ((noNeg h p).mp bad.2 i j (by simp [i,j])))

lemma last_gap (hn : 2 ≤ n) (hd : D ∈ world n) :
    -((n-1 : ℕ):ℤ) ∈ D ↔ ((n-1 : ℕ):ℤ) ∉ D := by
  have x := (nonempty_gap (by omega) hd).2 (n-1) (by omega) (by omega)
  refine ⟨?_,fun h => x.resolve_left h⟩
  intro h1 h2
  obtain ⟨p,rfl⟩ := mem_world.mp hd
  obtain ⟨⟨i,j⟩,h,e⟩ := Finset.mem_image.mp h1
  obtain ⟨⟨u,v⟩,k,f⟩ := Finset.mem_image.mp h2
  have l : i ≤ j := (Finset.mem_filter.mp h).2
  have r : u ≤ v := (Finset.mem_filter.mp k).2
  change ((p.symm i).val:ℤ)-(p.symm j).val = -((n-1:ℕ):ℤ) at e
  change ((p.symm u).val:ℤ)-(p.symm v).val = ((n-1:ℕ):ℤ) at f
  have h₁ : i = v := p.symm.injective (Fin.ext (by omega))
  have h₂ : j = u := p.symm.injective (Fin.ext (by omega))
  have : i = j := by omega
  rw [this] at e; omega


lemma code_spec {d : ℕ} : d ∈ code n D ↔ 0 < d ∧ d < n ∧ (d:ℤ) ∉ D := by
  simp only [code,Finset.mem_filter,Finset.mem_Ico]
  tauto

lemma first_gap (hk : k<n) (h : ¬ ∀ d : ℕ, 0<d → d≤k → (d:ℤ) ∈ D) :
    ∃ m : ℕ, m ∈ Finset.Icc 1 k ∧ (m:ℤ) ∉ D ∧
      ∀ d : ℕ, 0<d → d < m → (d:ℤ) ∈ D := by
  push Not at h
  obtain ⟨d,hd,he,hf⟩ := h
  have mem : d ∈ code n D := code_spec.mpr ⟨hd,by omega,hf⟩
  have ne : (code n D).Nonempty := ⟨_,mem⟩
  let m := (code n D).min' ne
  have c := code_spec.mp (Finset.min'_mem _ ne)
  have l : m ≤ d := Finset.min'_le _ _ mem
  refine ⟨m, Finset.mem_Icc.mpr ⟨c.1,by omega⟩,c.2.2,?_⟩
  intro i hi il
  by_contra bad
  exact (not_le_of_gt il) (Finset.min'_le _ _ (code_spec.mpr ⟨hi,by omega,bad⟩))

lemma bdry_spec (hn : 2 ≤ n) (hk : k < n) :
    D ∈ bdry n k ↔ D ∈ world n ∧
      ((∀ d : ℕ, 0<d → d≤k → -(d:ℤ) ∈ D) ∨
       (∀ d : ℕ, 0<d → d≤k → (d:ℤ) ∈ D)) := by
  rw [bdry, Finset.mem_filter]
  refine and_congr_right fun hd => ?_
  constructor
  · intro h
    by_contra! bad
    obtain ⟨m,hm,pm,im⟩ := first_gap (D:=D) hk (by push Not; exact bad.2)
    obtain ⟨b,hb,pb,ib⟩ := first_gap (D:=neg D) hk (by simp only [mem_neg]; push Not; exact bad.1)
    simp only [mem_neg] at pb ib
    have hmb : m ≠ b := by
      intro e
      subst b
      obtain ⟨u,v⟩ := Finset.mem_Icc.mp hm
      exact ((nonempty_gap (by omega) hd).2 m u (by omega)).elim pm pb
    exact h ⟨(m,b),Finset.mem_product.mpr ⟨hm,hb⟩,hmb,pm,pb,im,ib⟩
  · rintro ha ⟨⟨m,b⟩,hx,_,pm,pb,_⟩
    obtain ⟨hm,hb⟩ := Finset.mem_product.mp hx
    obtain ⟨hm1,hm2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hb1,hb2⟩ := Finset.mem_Icc.mp hb
    exact ha.elim (fun h => pb (h b hb1 hb2)) (fun h => pm (h m hm1 hm2))

lemma good_one_side (hn : 2 ≤ n) (hk : k+2 ≥ n) (h : D ∈ world n)
    (hneg : ∀ d : ℕ, 0<d → d≤k → -(d:ℤ) ∈ D) :
    D ∈ good n k ∨ neg D ∈ good n k := by
  by_cases e : (code n D).Nonempty
  · exact .inl (Finset.mem_filter.mpr ⟨h,hneg,e⟩)
  right
  have all (d : ℕ) (h₁ : 0<d) (h₂ : d<n) : (d:ℤ) ∈ D := by
    by_contra m
    exact e ⟨d,code_spec.mpr ⟨h₁,h₂,m⟩⟩
  have hlast : -((n-1:ℕ):ℤ) ∉ D := by
    simpa only [last_gap hn h,not_not] using all (n-1) (by omega) (by omega)
  have hh : k < n-1 := by
    by_contra! bad
    exact hlast (hneg _ (by omega) bad)
  refine Finset.mem_filter.mpr ⟨world_neg h,?_,n-1,code_spec.mpr ⟨by omega,by omega,?_⟩⟩
  · intro d a b
    simpa using all d a (by omega)
  · simpa using hlast

lemma split_bdry (hn : 2 ≤ n) (hk : k < n) (he : n ≤ k+2) :
    bdry n k = good n k ∪ (good n k).image neg := by
  ext D
  have rev : D ∈ (good n k).image neg ↔ neg D ∈ good n k := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      simpa using hx
    · exact fun h => Finset.mem_image.mpr ⟨neg D,h,neg_neg_set D⟩
  rw [bdry_spec hn hk,Finset.mem_union,rev]
  constructor
  · rintro ⟨h,h₁|h₂⟩
    · exact good_one_side hn he h h₁
    · have x := good_one_side hn he (world_neg h) (by
        intro d hd l; simpa using h₂ d hd l)
      rw [neg_neg_set] at x
      exact x.symm
  · rintro (h|h)
    · exact ⟨(Finset.mem_filter.mp h).1, .inl (Finset.mem_filter.mp h).2.1⟩
    · have h' := Finset.mem_filter.mp h
      have w := world_neg h'.1
      rw [neg_neg_set] at w
      exact ⟨w,.inr (by intro d hd l; simpa using h'.2.1 d hd l)⟩

lemma count_bdry (hn : 2 ≤ n) (hk : k < n) (he : n ≤ k+2) :
    (bdry n k).card = 2*(good n k).card := by
  have inc : Function.Injective neg := Function.LeftInverse.injective neg_neg_set
  have dis : Disjoint (good n k) ((good n k).image neg) := by
    rw [Finset.disjoint_left]
    intro Y h v
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp v
    obtain ⟨hW,up,i,hi⟩ := Finset.mem_filter.mp hD
    obtain ⟨_,dn,j,hj⟩ := Finset.mem_filter.mp h
    obtain ⟨a,b,c⟩ := code_spec.mp hi
    obtain ⟨d,e,f⟩ := code_spec.mp hj
    rw [mem_neg] at f
    have i1 : k < i := by
      by_contra! r
      exact c (by simpa using dn i a r)
    have j1 : k < j := by
      by_contra! r
      exact f (up j d r)
    have eq : j = i := by omega
    subst j
    exact ((nonempty_gap (by omega) hW).2 i a b).elim c f
  rw [split_bdry hn hk he, Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ inc, two_mul]


lemma family_spec : S ∈ family n ↔ (∀ d ∈ S, 0 < d ∧ d < n) ∧
    ∀ x ∈ S, ∀ y ∈ S, x+y < n → x+y ∈ S := by
  simp only [family, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_Ico]
  rfl

lemma in_family (hD : D ∈ world n) : code n D ∈ family n := by
  obtain ⟨p,rfl⟩ := mem_world.mp hD
  apply family_spec.mpr
  simp only [code_spec]
  constructor
  · exact fun d h => ⟨h.1,h.2.1⟩
  rintro x ⟨a,b,c⟩ y ⟨u,v,w⟩ h
  refine ⟨by omega,h,(noPos (by omega) p).mpr ?_⟩
  intro i j e
  let l : Fin n := ⟨i.val+x,by omega⟩
  exact lt_trans ((noPos a p).mp c i l rfl) ((noPos u p).mp w l j (by dsimp [l]; omega))

lemma reach_code (hn : 2 ≤ n) (hk : k < n)
    (hs : S ∈ family n) (hne : S.Nonempty) (hfinal : k = n-1 → n-1 ∈ S) :
    ∃ D ∈ good n k, code n D = S := by
  obtain ⟨hr,hadd⟩ := family_spec.mp hs
  have all (one : 1 ∈ S) (d : ℕ) (a : 0 < d) (b : d < n) : d ∈ S := by
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases h : d = 0
      · simpa [h]
      · exact hadd d (ih (by omega) (by omega)) 1 one b
  let w (i : Fin n) := if i.val = 0 ∨ i.val ∈ S then n+i.val else i.val
  obtain ⟨p,hp⟩ := orderRanks w
  have positive (d : ℕ) (a : 0 < d) (b : d < n) :
      (d:ℤ) ∉ diffSet n p.symm ↔ d ∈ S := by
    rw [noPos a]
    constructor
    · intro h
      by_contra bad
      let z : Fin n := ⟨0,by omega⟩
      let y : Fin n := ⟨d,b⟩
      refine lt_asymm (h z y (by simp [z,y])) (hp y z ?_)
      simp [w,y,z,bad,a.ne',b]
    · intro hd i j e
      apply hp
      by_cases m : i.val = 0 ∨ i.val ∈ S
      · have H : j.val ∈ S := by
          rw [e]
          rcases m with h|h
          · simpa [h]
          · exact hadd i.val h d hd (by omega)
        simp only [w,if_pos m,if_pos (Or.inr H : j.val = 0 ∨ j.val ∈ S)]
        omega
      · simp only [w,if_neg m]
        split <;> omega
  have eq : code n (diffSet n p.symm) = S := by
    ext d
    rw [code_spec]
    exact ⟨fun h => (positive d h.1 h.2.1).mp h.2.2,
      fun h => ⟨(hr d h).1,(hr d h).2,(positive d (hr d h).1 (hr d h).2).mpr h⟩⟩
  have inw : diffSet n p.symm ∈ world n := mem_world.mpr ⟨p,rfl⟩
  refine ⟨_,Finset.mem_filter.mpr ⟨inw,?_,eq.symm ▸ hne⟩,eq⟩
  intro d a e
  by_cases hd : d ∈ S
  · exact ((nonempty_gap (by omega) inw).2 d a (by omega)).resolve_left
      ((positive d a (by omega)).mpr hd)
  have hl : d+1 < n := by
    by_contra! g
    exact hd (by rw [show d=n-1 by omega]; exact hfinal (by omega))
  have h1 : 1 ∉ S := fun h => hd (all h d a (by omega))
  let i : Fin n := ⟨1,hn⟩
  let j : Fin n := ⟨d+1,hl⟩
  by_contra m
  refine lt_asymm ((noNeg a p).mp m i j (by dsimp [i,j];omega)) (hp i j ?_)
  simp only [w,i,j,show ¬ ((1:ℕ)=0 ∨ 1 ∈ S) by simp [h1], if_false]
  split <;> omega

lemma in_range (hD : D ∈ world n) {z : ℤ} (hz : z ∈ D) : -(n:ℤ)<z ∧ z<n := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hD
  obtain ⟨⟨i,j⟩,_,e⟩ := Finset.mem_image.mp hz
  change ((p i).val:ℤ) - (p j).val = z at e
  omega

lemma good_injective (hn : 2 ≤ n) (he : n ≤ k+2) :
    Set.InjOn (code n) (good n k : Set (Finset ℤ)) := by
  intro D hD E hE eq
  obtain ⟨a,up,_⟩ := Finset.mem_filter.mp hD
  obtain ⟨b,dn,_⟩ := Finset.mem_filter.mp hE
  have plus (i : ℕ) (hi : 0 < i) (il : i < n) : (i:ℤ) ∈ D ↔ (i:ℤ) ∈ E := by
    have h := Finset.ext_iff.mp eq i
    simpa only [code_spec,hi,il,true_and,not_iff_not] using h
  ext z
  by_cases r : -(n:ℤ) < z ∧ z < n
  · rcases lt_trichotomy z 0 with hz|hz|hz
    · let i := z.natAbs
      have e : z = -(i:ℤ) := by dsimp [i];omega
      by_cases low : i≤k
      · rw [e]
        exact iff_of_true (up i (by omega) low) (dn i (by omega) low)
      · rw [e,show i = n-1 by omega,last_gap hn a,last_gap hn b,plus _ (by omega) (by omega)]
    · subst z
      exact iff_of_true (nonempty_gap (by omega) a).1 (nonempty_gap (by omega) b).1
    · have h := plus z.natAbs (by omega) (by omega)
      rwa [show (z.natAbs:ℤ)=z by omega] at h
  · exact iff_of_false (fun h => r (in_range a h)) (fun h => r (in_range b h))


lemma empty_mem (n : ℕ) : ∅ ∈ family n := family_spec.mpr (by simp)

lemma count_out (hn : 2 ≤ n) : (bdry n (n-2)).card = 2*((family n).card-1) := by
  have eq : (good n (n-2)).image (code n) = (family n).erase ∅ := by
    ext S
    rw [Finset.mem_image,Finset.mem_erase]
    constructor
    · rintro ⟨D,hD,rfl⟩
      obtain ⟨h,_,ne⟩ := Finset.mem_filter.mp hD
      exact ⟨ne.ne_empty,in_family h⟩
    · exact fun h => reach_code hn (by omega) h.2 (Finset.nonempty_iff_ne_empty.mpr h.1)
        (by intro he; omega)
  rw [count_bdry hn (by omega) (by omega),← Finset.card_image_iff.mpr
      (good_injective (k:=n-2) hn (by omega)),eq,Finset.card_erase_of_mem (empty_mem _)]

lemma count_top (hn : 2 ≤ n) : (bdry n (n-1)).card = 2*(family (n-1)).card := by
  let F (S : Finset ℕ) := insert (n-1) S
  have inv (S : Finset ℕ) (hs : S ∈ family (n-1)) : (F S).erase (n-1) = S :=
    Finset.erase_insert (fun h => (lt_irrefl _ ((family_spec.mp hs).1 _ h).2))
  have inj : Set.InjOn F (family (n-1) : Set (Finset ℕ)) := by
    intro S hs T ht e
    exact (inv S hs).symm.trans ((congrArg (fun U : Finset ℕ => U.erase (n-1)) e).trans (inv T ht))
  have eq : (good n (n-1)).image (code n) = (family (n-1)).image F := by
    ext S
    rw [Finset.mem_image,Finset.mem_image]
    constructor
    · rintro ⟨D,hD,rfl⟩
      obtain ⟨h,up,_⟩ := Finset.mem_filter.mp hD
      have hm : n-1 ∈ code n D := code_spec.mpr
        ⟨by omega,by omega,(last_gap hn h).mp (up _ (by omega) le_rfl)⟩
      refine ⟨(code n D).erase (n-1),family_spec.mpr ?_,Finset.insert_erase hm⟩
      obtain ⟨r,a⟩ := family_spec.mp (in_family h)
      simp only [Finset.mem_erase]
      constructor
      · rintro d ⟨ne,hd⟩
        have := r d hd
        omega
      · rintro x ⟨_,hx⟩ y ⟨_,hy⟩ hxy
        exact ⟨ne_of_lt hxy,a x hx y hy (by omega)⟩
    · rintro ⟨T,ht,rfl⟩
      have hm : n-1 ∈ F T := Finset.mem_insert_self _ _
      refine reach_code hn (by omega) (family_spec.mpr ?_) ⟨_,hm⟩ (fun _ => hm)
      obtain ⟨r,a⟩ := family_spec.mp ht
      have b (d : ℕ) (hd : d ∈ F T) : 0 < d ∧ d < n := by
        rcases Finset.mem_insert.mp hd with e|m
        · omega
        · have := r d m
          omega
      refine ⟨b,?_⟩
      intro x hx y hy hxy
      have := b x hx
      have := b y hy
      by_cases e : x+y = n-1
      · exact e.symm ▸ hm
      exact Finset.mem_insert.mpr (.inr (a x ((Finset.mem_insert.mp hx).resolve_left (by omega))
        y ((Finset.mem_insert.mp hy).resolve_left (by omega)) (by omega)))
  rw [count_bdry hn (by omega) (by omega),← Finset.card_image_iff.mpr
      (good_injective (k:=n-1) hn (by omega)),eq,Finset.card_image_iff.mpr inj]

lemma tiny (hn : n ≤ 1) : (bdry n 0).card = 1 := by
  have : Subsingleton (Fin n) := ⟨fun i j => Fin.ext (by omega)⟩
  have hw : world n = {diffSet n (Equiv.refl _)} := by
    ext D
    rw [mem_world,Finset.mem_singleton]
    constructor
    · rintro ⟨p,rfl⟩
      exact congrArg _ (Subsingleton.elim _ _)
    · rintro rfl
      exact ⟨Equiv.refl _,rfl⟩
  simp [bdry,hw]

lemma tiny_two : (family 2).card = 2 := by
  have eq : Finset.Ico 1 2 = {1} := by decide
  have same : family 2 = (Finset.Ico 1 2).powerset := by
    apply Finset.filter_true_of_mem
    intro S hs x hx y hy h
    have a := Finset.mem_Ico.mp (Finset.mem_powerset.mp hs hx)
    have b := Finset.mem_Ico.mp (Finset.mem_powerset.mp hs hy)
    omega
  rw [same,eq,Finset.card_powerset,Finset.card_singleton,pow_one]

private def cs (m u f : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ico m u).powerset.filter fun S => ∀ x ∈ S, ∀ y ∈ S, x+y<f → x+y∈S

-- Source: https://lefttosolve.com/p/oeis-a343419 (desk notes 2396973 and 2396976).
-- In the high-minimum range one neutral position can be removed at each
-- step, reducing all odd boundaries above 17 to the same bounded check.

private theorem mem_cs {m u f : ℕ} {S : Finset ℕ} :
    S ∈ cs m u f ↔
    (∀ x ∈ S, m ≤ x ∧ x < u) ∧ (∀ x ∈ S, ∀ y ∈ S, x+y < f → x+y ∈ S) := by
  simp only [cs, Finset.mem_filter, Finset.mem_powerset]
  exact and_congr_left' ⟨fun h x hx => Finset.mem_Ico.mp (h hx),
    fun h x hx => Finset.mem_Ico.mpr (h x hx)⟩

private theorem split_min (m u f : ℕ) :
    (cs m u f).card = ((cs m u f).filter fun S => m ∈ S).card + (cs (m+1) u f).card := by
  have eq : ((cs m u f).filter fun S => m ∉ S) = cs (m+1) u f := by
    ext S
    rw [Finset.mem_filter, mem_cs, mem_cs]
    constructor
    · rintro ⟨⟨r,s⟩,h⟩
      refine ⟨fun x hx => ?_,s⟩
      have p := r x hx
      have ne : x ≠ m := fun eq => h (eq ▸ hx)
      omega
    · rintro ⟨r,s⟩
      exact ⟨⟨fun x hx => by have := r x hx; omega,s⟩,
        fun hm => by have := r m hm; omega⟩
  rw [← eq]
  exact (Finset.card_filter_add_card_filter_not (fun S => m ∈ S)).symm

private theorem small_min (f m : ℕ) (hm : 1 ≤ m) (hf : 2*m < f) :
    ((cs m f (f+1)).filter fun S => m ∈ S).card ≤
    ((cs m (f-1) (f-1)).filter fun S => m ∈ S).card := by
  by_cases one : m = 1
  · have emp : ((cs m f (f+1)).filter fun S => m ∈ S) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro S h
      obtain ⟨h,hmS⟩ := Finset.mem_filter.mp h
      obtain ⟨r,s⟩ := mem_cs.mp h
      have aux : ∀ i : ℕ, m ≤ i → i ≤ f → i ∈ S := by
        intro i
        induction i with
        | zero => omega
        | succ i ih =>
          intro lo hi
          by_cases e : i+1 = m
          · exact e.symm ▸ hmS
          have h' := s i (ih (by omega) (by omega)) m hmS (by omega)
          exact one ▸ h'
      have := r f (aux f (by omega) le_rfl)
      omega
    rw [emp, Finset.card_empty]
    exact Nat.zero_le _
  let swap := Equiv.swap (f-1) (f-m)
  have fixed : ∀ x, x ≠ f-1 → x ≠ f-m → swap x = x :=
    fun _ hx hy => Equiv.swap_apply_of_ne_of_ne hx hy
  have shift : swap (f-1) = f-m := Equiv.swap_apply_left _ _
  have keep : swap m = m := fixed m (by omega) (by omega)
  apply Finset.card_le_card_of_injOn (fun S => S.image swap)
  · intro S h
    obtain ⟨h,hmS⟩ := Finset.mem_filter.mp h
    obtain ⟨r,s⟩ := mem_cs.mp h
    have ban : f ∉ S := fun w => by have := r f w; omega
    have missing : f-m ∉ S := by
      intro hw
      have hw' := s m hmS (f-m) hw (by omega)
      rw [Nat.add_sub_of_le (show m ≤ f by omega)] at hw'
      exact ban hw'
    have map : ∀ x ∈ S, m ≤ swap x ∧ swap x < f-1 ∧ (swap x = x ∨ swap x = f-m) := by
      intro x hx
      by_cases e : x = f-1
      · rw [e,shift]; omega
      have ne : x ≠ f-m := fun eq => missing (eq ▸ hx)
      rw [fixed x e ne]
      have := r x hx
      omega
    refine Finset.mem_filter.mpr ⟨mem_cs.mpr ⟨?_,?_⟩, Finset.mem_image.mpr ⟨m,hmS,keep⟩⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(map x hx).1,(map x hx).2.1⟩
    · intro a ha b hb hab
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      have h1 := map x hx
      have h2 := map y hy
      have ex : swap x = x := by omega
      have ey : swap y = y := by omega
      rw [ex,ey]
      have hh := s x hx y hy (by omega)
      have ne : x+y ≠ f-m := fun eq => missing (eq ▸ hh)
      exact Finset.mem_image.mpr ⟨x+y,hh,fixed _ (by omega) ne⟩
  · intro S _ T _ e
    exact Finset.image_injective swap.injective e

private theorem move_min {f m : ℕ} (hm : 1 ≤ m) (h : 2*(m-1) < f)
    (ht : (cs m f (f+1)).card ≤ (cs m (f-1) (f-1)).card) :
    (cs 1 f (f+1)).card ≤ (cs 1 (f-1) (f-1)).card := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : m = 0
    · subst m; exact ht
    apply ih (by omega) (by omega)
    rw [split_min m f,split_min m (f-1)]
    exact Nat.add_le_add (small_min f m (by omega) (by omega)) ht

private theorem peel (m u f : ℕ) (h : 2*m ≤ u) (cut : f ≤ 3*m) :
    (cs (m+1) (u+2) (f+2)).card = (cs m u f).card * 2 := by
  let up := fun x : ℕ => if x < 2*m then x+1 else x+2
  let d := 2*m+1
  let down := fun S : Finset ℕ => (Finset.Ico m u).filter fun x => up x ∈ S
  let back := fun x : ℕ => if x < d then x-1 else x-2
  have lo : ∀ x, x+1 ≤ up x ∧ up x ≤ x+2 ∧ up x ≠ d := by
    intro x
    dsimp [up,d]; split <;> omega
  have undo : ∀ x, back (up x) = x := by
    intro x
    dsimp [up,back,d]
    split_ifs <;> omega
  have inj : Function.Injective up := Function.LeftInverse.injective (show Function.LeftInverse back up from undo)
  have inv : ∀ z, m+1 ≤ z → z < u+2 → z ≠ d →
      m ≤ back z ∧ back z < u ∧ up (back z) = z := by
    intro z hz hzu ne
    dsimp [up,back,d] at *
    split_ifs <;> omega
  let expand := fun p : Finset ℕ × Bool =>
    if p.2 then insert d (p.1.image up) else p.1.image up
  have spec : ∀ p : Finset ℕ × Bool, ∀ z, z ∈ expand p ↔
      (z = d ∧ p.2 = true) ∨ ∃ x ∈ p.1, up x = z := by
    rintro ⟨S,b⟩ z
    cases b <;> simp [expand]
  have bit : ∀ p, d ∈ expand p ↔ p.2 = true := by
    intro p
    rw [spec]
    exact ⟨fun h => h.elim And.right (by rintro ⟨x,_,e⟩; exact ((lo x).2.2 e).elim),
      fun h => Or.inl ⟨rfl,h⟩⟩
  have old : ∀ p x, up x ∈ expand p ↔ x ∈ p.1 := by
    intro p x
    rw [spec]
    constructor
    · rintro (⟨e,_⟩|⟨y,hy,e⟩)
      · exact ((lo x).2.2 e).elim
      · rwa [← inj e]
    · exact fun hx => Or.inr ⟨x,hx,rfl⟩
  have good : ∀ p, p ∈ (cs m u f) ×ˢ (Finset.univ : Finset Bool) →
      expand p ∈ cs (m+1) (u+2) (f+2) := by
    intro p hp
    obtain ⟨r,s⟩ := mem_cs.mp (Finset.mem_product.mp hp).1
    have range : ∀ z ∈ expand p, m+1 ≤ z ∧ z < u+2 := by
      intro z hz
      rcases (spec p z).mp hz with ⟨rfl,_⟩|⟨x,hx,rfl⟩
      · dsimp [d]; omega
      · have := r x hx
        have := lo x
        omega
    refine mem_cs.mpr ⟨range,?_⟩
    intro a ha b hb ab
    have l := range a ha
    have k := range b hb
    have da : a ≠ d := by dsimp [d]; omega
    have db : b ≠ d := by dsimp [d]; omega
    obtain ⟨x,hx,rfl⟩ := ((spec p a).mp ha).resolve_left (fun h => da h.1)
    obtain ⟨y,hy,rfl⟩ := ((spec p b).mp hb).resolve_left (fun h => db h.1)
    have rx := r x hx
    have ry := r y hy
    have lx := lo x
    have ly := lo y
    have z := s x hx y hy (by omega)
    have plus : up (x+y) = up x + up y := by
      dsimp [up]
      split_ifs <;> omega
    rw [← plus]
    exact (old p _).mpr z
  have size : (Finset.univ : Finset Bool).card = 2 := by decide
  conv_rhs => rw [← size, ← Finset.card_product]
  symm
  apply Finset.card_bij (fun p _ => expand p) good
  · intro p _ q _ e
    refine Prod.ext (Finset.ext fun x => ?_) ?_
    · rw [← old p x,e,old q x]
    · apply Bool.eq_iff_iff.mpr
      rw [← bit p, e, bit q]
  · intro S hS
    obtain ⟨r,s⟩ := mem_cs.mp hS
    let p : Finset ℕ × Bool := (down S,decide (d ∈ S))
    have pack : down S ∈ cs m u f := by
      refine mem_cs.mpr ⟨fun x hx => Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1,?_⟩
      intro x hx y hy xy
      obtain ⟨rx,hx⟩ := Finset.mem_filter.mp hx
      obtain ⟨ry,hy⟩ := Finset.mem_filter.mp hy
      obtain ⟨lx,ux⟩ := Finset.mem_Ico.mp rx
      obtain ⟨ly,uy⟩ := Finset.mem_Ico.mp ry
      have ex : up x = x+1 := if_pos (by omega)
      have ey : up y = y+1 := if_pos (by omega)
      have ez : up (x+y) = x+y+2 := if_neg (by omega)
      have inc := s (up x) hx (up y) hy (by omega)
      have sumr := r _ inc
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),?_⟩
      rwa [show up (x+y) = up x + up y by omega]
    refine ⟨p, Finset.mem_product.mpr ⟨pack,Finset.mem_univ _⟩,?_⟩
    ext z
    by_cases e : z = d
    · subst z
      rw [bit]
      simp [p]
    rw [spec]
    constructor
    · rintro (⟨h,_⟩|⟨x,hx,rfl⟩)
      · exact (e h).elim
      · exact (Finset.mem_filter.mp hx).2
    · intro hz
      obtain ⟨h0,h1,h2⟩ := inv z (r z hz).1 (r z hz).2 e
      exact Or.inr ⟨back z,Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨h0,h1⟩,h2.symm ▸ hz⟩,h2⟩

set_option maxHeartbeats 8000000 in
private theorem odd_core (m : ℕ) (hm : 6 ≤ m) :
    (cs m (2*m+5) (2*m+6)).card ≤ (cs m (2*m+4) (2*m+4)).card := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : m = 5
    · subst m
      decide +kernel
    have g : 6 ≤ m := by omega
    rw [show 2*(m+1)+5=2*m+5+2 by omega,show 2*(m+1)+6=2*m+6+2 by omega,
      show 2*(m+1)+4=2*m+4+2 by omega,peel m _ _ (by omega) (by omega),
      peel m _ _ (by omega) (by omega)]
    exact Nat.mul_le_mul_right 2 (ih g)

private theorem even_core (m : ℕ) (hm : 1 ≤ m) :
    (cs m (2*m) (2*m+1)).card ≤ (cs m (2*m-1) (2*m-1)).card := by
  let drop := fun x : ℕ => x-1
  have strict : ∀ S ∈ cs m (2*m) (2*m+1), ∀ x ∈ S, m < x ∧ x < 2*m := by
    intro S hS x hx
    obtain ⟨r,s⟩ := mem_cs.mp hS
    have h := r x hx
    by_contra bad
    have z := r _ (s x hx x hx (by omega))
    omega
  apply Finset.card_le_card_of_injOn (fun S => S.image drop)
  · intro S hS
    have range : ∀ x ∈ S.image drop, m ≤ x ∧ x < 2*m-1 := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      have h := strict S hS y hy
      dsimp [drop]; omega
    exact mem_cs.mpr ⟨range,fun x hx y hy h => by
      have := range x hx
      have := range y hy
      omega⟩
  · intro S hS T hT e
    change S.image drop = T.image drop at e
    ext x
    constructor
    · intro hx
      have y := Finset.mem_image_of_mem drop hx
      rw [e] at y
      obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp y
      dsimp [drop] at eq
      have := strict S hS _ hx
      have := strict T hT _ hz
      rwa [show x = z by omega]
    · intro hx
      have y := Finset.mem_image_of_mem drop hx
      rw [← e] at y
      obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp y
      dsimp [drop] at eq
      have := strict S hS _ hz
      have := strict T hT _ hx
      rwa [show x = z by omega]

set_option maxHeartbeats 8000000 in
private theorem missing_top (f : ℕ) (hf : 2 ≤ f) :
    (cs 1 f (f+1)).card ≤ (cs 1 (f-1) (f-1)).card := by
  by_cases even : f%2=0
  · let m := f/2
    have eq : f=2*m := by dsimp [m]; omega
    rw [eq]
    exact move_min (by omega : 1 ≤ m) (by omega) (even_core m (by omega))
  by_cases big : 17 ≤ f
  · let m := (f-5)/2
    have eq : f=2*m+5 := by dsimp [m]; omega
    have h : 6 ≤ m := by omega
    rw [eq]
    apply move_min (by omega : 1 ≤ m) (by omega)
    rw [show 2*m+5-1=2*m+4 by omega]
    exact odd_core m h
  have cases : f = 3 ∨ f = 5 ∨ f = 7 ∨ f = 9 ∨ f = 11 ∨ f = 13 ∨ f = 15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact move_min (by decide : 1 ≤ 1) (by decide) (by decide +kernel)
  · exact move_min (by decide : 1 ≤ 1) (by decide) (by decide +kernel)
  · exact move_min (by decide : 1 ≤ 1) (by decide) (by decide +kernel)
  · exact move_min (by decide : 1 ≤ 2) (by decide) (by decide +kernel)
  · exact move_min (by decide : 1 ≤ 3) (by decide) (by decide +kernel)
  · exact move_min (by decide : 1 ≤ 4) (by decide) (by decide +kernel)
  · exact move_min (by decide : 1 ≤ 5) (by decide) (by decide +kernel)

theorem fib (n : ℕ) (hn : 3 ≤ n) :
    (family n).card ≤ (family (n-1)).card + (family (n-2)).card := by
  let f := n-1
  have top : ((family n).filter fun S => f ∈ S).card ≤ (family (n-1)).card := by
    apply Finset.card_le_card_of_injOn (fun S => S.erase f)
    · intro S hS
      obtain ⟨hS,ht⟩ := Finset.mem_filter.mp hS
      change S ∈ cs 1 n n at hS
      obtain ⟨r,s⟩ := mem_cs.mp hS
      change _ ∈ cs 1 (n-1) (n-1)
      refine mem_cs.mpr ⟨?_,?_⟩
      · intro x hx
        obtain ⟨ne,hx⟩ := Finset.mem_erase.mp hx
        have := r x hx
        dsimp [f] at ne
        omega
      · intro x hx y hy h
        exact Finset.mem_erase.mpr ⟨h.ne, s _ (Finset.mem_erase.mp hx).2 _
          (Finset.mem_erase.mp hy).2 (by omega)⟩
    · intro S hS T hT e
      change S.erase f = T.erase f at e
      rw [← Finset.insert_erase (Finset.mem_filter.mp hS).2, e,
        Finset.insert_erase (Finset.mem_filter.mp hT).2]
  have bottom : ((family n).filter fun S => f ∉ S).card ≤ (family (n-2)).card := by
    have inj : ((family n).filter fun S => f ∉ S) ⊆ cs 1 f (f+1) := by
      intro S hS
      obtain ⟨hS,ht⟩ := Finset.mem_filter.mp hS
      change S ∈ cs 1 n n at hS
      obtain ⟨r,s⟩ := mem_cs.mp hS
      refine mem_cs.mpr ⟨?_,?_⟩
      · intro x hx
        have ne : x ≠ f := fun e => ht (e ▸ hx)
        have := r x hx
        dsimp [f] at *
        omega
      · exact fun x hx y hy h => s x hx y hy (by dsimp [f] at *; omega)
    exact (Finset.card_le_card inj).trans (missing_top f (by dsimp [f]; omega))
  rw [← Finset.card_filter_add_card_filter_not (s := family n) (fun S => f ∈ S)]
  exact Nat.add_le_add top bottom

theorem finish (n : ℕ) (hn : 1 ≤ n) :
    (bdry n (n-2)).card ≤ (bdry (n-1) (n-2)).card + (bdry (n-1) (n-3)).card := by
  by_cases h : n = 1
  · subst n
    change (bdry 1 0).card ≤ (bdry 0 0).card + (bdry 0 0).card
    rw [tiny (n:=1) le_rfl,tiny (n:=0) (by omega)]
    omega
  by_cases h' : n = 2
  · subst n
    rw [count_out (by omega),tiny_two]
    change 2*(2-1) ≤ (bdry 1 0).card + (bdry 1 0).card
    rw [tiny (n:=1) le_rfl]
  have a := count_top (n:=n-1) (by omega)
  have b := count_out (n:=n-1) (by omega)
  rw [show n-1-1=n-2 by omega] at a
  rw [show n-1-2=n-3 by omega] at b
  rw [count_out (by omega),a,b]
  have c := fib n (by omega)
  omega

end Outer343419
end

theorem OMA.solution : OMA.R_oeis_a343419_R3.H3 := by
  intro n hn
  exact Outer343419.finish n hn
