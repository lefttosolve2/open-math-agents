import OMAReductions.R_mo_401753_R2
import Mathlib.Data.ZMod.Basic

-- Credit: @sunidhiashtekar. The elementary move and singleton/pair lemmas below
-- are adapted from @UlteriorAI's PR #157099 on divisibility chains.
namespace BacherPairProof

open OMA.S_mo_401753 Multiset

private theorem legal_pair (u v : ℕ) (r : Multiset ℕ) (hv : 0 < v) (hvu : v ≤ u) :
    Move (u ::ₘ v ::ₘ r) (if u = v then v ::ₘ r else (u - v) ::ₘ v ::ₘ r) := by
  exact ⟨u, v, cons_le_cons _ (cons_le_cons _ (zero_le _)), hv, hvu, by simp⟩

private theorem chosen_pair {p q r : Multiset ℕ} {a b x y : ℕ} (hxy : x ≤ y)
    (ep : p = y ::ₘ x ::ₘ r) (hab : b ≤ a)
    (selected : (a = y ∧ b = x) ∨ (a = x ∧ b = y))
    (eqn : q = (if a = b then p.erase a else (a - b) ::ₘ p.erase a)) :
    q = (if y = x then x ::ₘ r else (y - x) ::ₘ x ::ₘ r) := by
  rcases selected with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [ep] using eqn
  · have : a = b := by omega
    subst b
    simpa [ep] using eqn

private theorem singleton_loses {L : Set (Multiset ℕ)} (hL : IsPSet L) (a : ℕ) :
    a ::ₘ 0 ∈ L := by
  apply (hL _).2
  rintro q ⟨u, v, h, -⟩
  have := card_le_card h
  simp at this

private theorem pair_rule {L : Set (Multiset ℕ)} (hL : IsPSet L) {x y : ℕ}
    (hx : 0 < x) (hxy : x ≤ y) :
    (x ::ₘ y ::ₘ 0 ∈ L) ↔ (if y = x then x ::ₘ 0 else (y - x) ::ₘ x ::ₘ 0) ∉ L := by
  have ep : x ::ₘ y ::ₘ (0 : Multiset ℕ) = y ::ₘ x ::ₘ 0 := cons_swap ..
  constructor
  · intro h
    exact (hL _).1 h _ (ep ▸ legal_pair y x 0 hx hxy)
  · intro h
    apply (hL _).2
    rintro q ⟨a, b, hs, _, hba, eqn⟩
    have ha : a = x ∨ a = y := by
      simpa using (subset_of_le hs (mem_cons_self a _))
    have sel : (a = y ∧ b = x) ∨ (a = x ∧ b = y) := by
      rcases ha with rfl | rfl
      · have h' := (cons_le_cons_iff _).mp hs
        right
        exact ⟨rfl, by simpa using (subset_of_le h' (mem_cons_self b _))⟩
      · rw [ep] at hs
        have h' := (cons_le_cons_iff _).mp hs
        left
        exact ⟨rfl, by simpa using (subset_of_le h' (mem_cons_self b _))⟩
    rwa [chosen_pair hxy ep hba sel eqn]

/-- Starting at the identity, add either the second row to the first or the first
row to the second. The row sums follow precisely the reverse pair moves. -/
private def rows : List Bool → ℕ × ℕ × ℕ × ℕ
  | [] => (1,0,0,1)
  | b :: w =>
    let (a,c,d,e) := rows w
    if b then (a+d,c+e,d,e) else (a,c,d+a,e+c)

/-- The three transpositions in GL(2, F₂), acting on the three nonzero vectors. -/
private def transposes (a b c d : ZMod 2) : Prop :=
  (a,b,c,d) = (1,1,0,1) ∨ (a,b,c,d) = (1,0,1,1) ∨ (a,b,c,d) = (0,1,1,0)

private theorem parity_steps : ∀ a b c d : ZMod 2, a*d=b*c+1 →
    (transposes (a+c) (b+d) c d ↔ ¬ transposes a b c d) ∧
    (transposes a b (c+a) (d+b) ↔ ¬ transposes a b c d) := by
  change ∀ a b c d : Fin 2, a*d=b*c+1 →
    ((((a+c,b+d,c,d) = (1,1,0,1) ∨ (a+c,b+d,c,d) = (1,0,1,1) ∨ (a+c,b+d,c,d) = (0,1,1,0)) ↔
      ¬ ((a,b,c,d) = (1,1,0,1) ∨ (a,b,c,d) = (1,0,1,1) ∨ (a,b,c,d) = (0,1,1,0))) ∧
    (((a,b,c+a,d+b) = (1,1,0,1) ∨ (a,b,c+a,d+b) = (1,0,1,1) ∨ (a,b,c+a,d+b) = (0,1,1,0)) ↔
      ¬ ((a,b,c,d) = (1,1,0,1) ∨ (a,b,c,d) = (1,0,1,1) ∨ (a,b,c,d) = (0,1,1,0))))
  have bits (t : Fin 2) : t=0 ∨ t=1 := by omega
  intro a b c d
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;>
    rcases bits c with rfl | rfl <;> rcases bits d with rfl | rfl <;>
    simp [show (1 : Fin 2)+1 = 0 from rfl]

private theorem word_det (w : List Bool) {a b c d : ℕ} (hw : rows w = (a,b,c,d)) :
    a*d=b*c+1 := by
  induction w generalizing a b c d with
  | nil => simp [rows] at hw; obtain ⟨rfl,rfl,rfl,rfl⟩ := hw; decide
  | cons e w ih =>
    obtain ⟨i,j,k,l,hh⟩ : ∃ i j k l, rows w = (i,j,k,l) := by
      obtain ⟨i,j,k,l⟩ := rows w; exact ⟨_,_,_,_,rfl⟩
    have hd := ih hh
    cases e <;> simp [rows,hh] at hw <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := hw <;> nlinarith

private theorem word_loss (w : List Bool) (g : ℕ) (hg : 0 < g)
    {L : Set (Multiset ℕ)} (hL : IsPSet L) {a b c d : ℕ} (hw : rows w = (a,b,c,d)) :
    (g*(a+b) ::ₘ g*(c+d) ::ₘ 0 ∈ L) ↔ transposes a b c d := by
  induction w generalizing a b c d with
  | nil =>
    simp [rows] at hw
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hw
    have h := (pair_rule hL hg (le_refl g)).1
    have hn : g ::ₘ g ::ₘ 0 ∉ L := fun hg' => (by simpa using h hg' : g ::ₘ 0 ∉ L) (singleton_loses hL g)
    simpa [transposes] using hn
  | cons e w ih =>
    obtain ⟨i,j,k,l,hh⟩ : ∃ i j k l, rows w = (i,j,k,l) := by
      obtain ⟨i,j,k,l⟩ := rows w; exact ⟨_,_,_,_,rfl⟩
    have hd := word_det w hh
    have pp := parity_steps i j k l (by simpa using congrArg (fun m : ℕ => (m : ZMod 2)) hd)
    have hrow : 0 < i+j := by
      by_contra! h
      obtain ⟨rfl,rfl⟩ : i=0 ∧ j=0 := by omega
      simp at hd
    have hcol : 0 < k+l := by
      by_contra! h
      obtain ⟨rfl,rfl⟩ : k=0 ∧ l=0 := by omega
      simp at hd
    have hx := Nat.mul_pos hg hrow
    have hy := Nat.mul_pos hg hcol
    have prev := ih hh
    cases e <;> simp [rows,hh] at hw <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := hw
    · rw [show g*(k+i+(l+j)) = g*(k+l)+g*(i+j) by ring]
      rw [pair_rule hL hx (by omega), if_neg (by omega), Nat.add_sub_cancel]
      rw [Multiset.cons_swap (g*(k+l)) (g*(i+j)),prev]
      push_cast
      exact pp.2.symm
    · rw [show g*(i+k+(j+l)) = g*(i+j)+g*(k+l) by ring]
      rw [Multiset.cons_swap (g*(i+j)+g*(k+l)) (g*(k+l))]
      rw [pair_rule hL hy (by omega), if_neg (by omega), Nat.add_sub_cancel,prev]
      push_cast
      exact pp.1.symm

/-- Every positive pair is obtained from equal heaps by reverse Euclidean moves. -/
private theorem pair_word (x y : ℕ) (hx : 0<x) (hy : 0<y) :
    ∃ (g : ℕ) (w : List Bool) (a b c d : ℕ), 0<g ∧ rows w=(a,b,c,d) ∧
      x=g*(a+b) ∧ y=g*(c+d) := by
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨g,w,a,b,c,d,hg,hw,hx',hy'⟩ := pair_word x (y-x) hx (by omega)
    refine ⟨g,false::w,a,b,c+a,d+b,hg,by simp [rows,hw],hx',?_⟩
    calc y = (y-x)+x := by omega
         _ = g*(c+a+(d+b)) := by rw [hy',hx']; ring
  · exact ⟨x,[],1,0,0,1,hx,rfl,by simp,by simp⟩
  · obtain ⟨g,w,a,b,c,d,hg,hw,hx',hy'⟩ := pair_word (x-y) y (by omega) hy
    refine ⟨g,true::w,a+c,b+d,c,d,hg,by simp [rows,hw],?_,hy'⟩
    calc x = (x-y)+y := by omega
         _ = g*(a+c+(b+d)) := by rw [hx',hy']; ring
termination_by x+y
decreasing_by all_goals omega

/-- Losing pairs are exactly the scaled row sums of nonnegative determinant-one
matrices that induce a transposition modulo two. -/
theorem pair_certificate_iff (words : ∀ a b c d : ℕ, a*d=b*c+1 → ∃ w, rows w=(a,b,c,d)) {L : Set (Multiset ℕ)}
    (hL : IsPSet L) {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    (x ::ₘ y ::ₘ 0 ∈ L) ↔
      ∃ g a b c d : ℕ, 0<g ∧ x=g*(a+b) ∧ y=g*(c+d) ∧
        a*d=b*c+1 ∧ transposes a b c d := by
  constructor
  · intro h
    obtain ⟨g,w,a,b,c,d,hg,hw,hx',hy'⟩ := pair_word x y hx hy
    refine ⟨g,a,b,c,d,hg,hx',hy',word_det w hw,(word_loss w g hg hL hw).1 ?_⟩
    rwa [← hx',← hy']
  · rintro ⟨g,a,b,c,d,hg,rfl,rfl,hd,ht⟩
    obtain ⟨w,hw⟩ := words _ _ _ _ hd
    exact (word_loss w g hg hL hw).2 ht

private theorem decompose (a b c d : ℕ) (det : a*d = b*c+1) :
    ∃ w : List Bool, rows w = (a,b,c,d) := by
  by_cases h : c ≤ a ∧ d ≤ b
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h.1
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h.2
    have pos : 0 < c+d := by
      by_contra! hh
      have : c=0 := by omega
      have : d=0 := by omega
      simp_all
    have det' : u*d = v*c+1 := by nlinarith
    obtain ⟨w,hw⟩ := decompose u v c d det'
    exact ⟨true::w,by simp [rows,hw,Nat.add_comm]⟩
  by_cases h' : a ≤ c ∧ b ≤ d
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h'.1
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h'.2
    have pos : 0 < a+b := by
      by_contra! hh
      have : a=0 := by omega
      have : b=0 := by omega
      simp_all
    have det' : a*v = b*u+1 := by nlinarith
    obtain ⟨w,hw⟩ := decompose a b u v det'
    exact ⟨false::w,by simp [rows,hw,Nat.add_comm]⟩
  by_cases ac : a ≤ c
  · have db : d ≤ b := by omega
    have le := Nat.mul_le_mul ac db
    rw [Nat.mul_comm c b] at le
    omega
  · have inc : (c+1)*(b+1) ≤ a*d := Nat.mul_le_mul (by omega) (by omega)
    have hz : c+b=0 := by nlinarith
    have : b=0 := by omega
    have : c=0 := by omega
    subst b; subst c
    obtain ⟨rfl,rfl⟩ : a=1 ∧ d=1 := by simpa using det
    exact ⟨[],rfl⟩
termination_by a+b+c+d
decreasing_by all_goals omega

end BacherPairProof

open BacherPairProof

theorem OMA.solution : OMA.R_mo_401753_R2.H2 := by
  intro L hL x y hx hy
  exact pair_certificate_iff decompose hL hx hy
