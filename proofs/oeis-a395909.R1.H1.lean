import OMAReductions.R_oeis_a395909_R1

/-!
Wichmann's construction is complete at every parameter pair r≥1, s≥0.
The increment argument is adapted from Theorem 18 of Saarela and Vanhatalo,
"A Connection Between Unbordered Partial Words and Sparse Rulers",
https://arxiv.org/abs/2408.16335.
-/
namespace WichmannLowerBound
open OMA.S_oeis_a395909

abbrev a (r : ℤ) := 2*r+1
abbrev b (r : ℤ) := 2*r+2
abbrev h (r : ℤ) := 4*r+3
abbrev v (r : ℤ) := (r+1)*a r
abbrev w (r s : ℤ) := v r+s*h r
abbrev u (r s : ℤ) := w r s+(r+1)*b r
abbrev len (r s : ℤ) := u r s+r

/-- Each constructor represents a distance between two marks of Wichmann's ruler. -/
inductive Dist (r s : ℤ) : ℤ → Prop where
| bc (i j : ℤ) : 0 ≤ i → i ≤ r+1 → 0 ≤ j → j ≤ s → Dist r s (i*a r+j*h r)
| bd (i j : ℤ) : 0 ≤ i → i ≤ r+1 → 0 ≤ j → j ≤ r+1 → Dist r s (i*a r+s*h r+j*b r)
| cd (i j : ℤ) : 0 ≤ i → i ≤ s → 0 ≤ j → j ≤ r+1 → Dist r s (i*h r+j*b r)
| ab (t i : ℤ) : 0 ≤ t → t ≤ r → 0 ≤ i → i ≤ r+1 → Dist r s (i*a r-t)
| ac (t i : ℤ) : 0 ≤ t → t ≤ r → 0 ≤ i → i ≤ s → Dist r s (v r+i*h r-t)
| ad (t i : ℤ) : 0 ≤ t → t ≤ r → 0 ≤ i → i ≤ r+1 → Dist r s (w r s+i*b r-t)
| de (i t : ℤ) : 0 ≤ i → i ≤ r+1 → 0 ≤ t → t ≤ r → Dist r s (i*b r+t)
| ce (i t : ℤ) : 0 ≤ i → i ≤ s → 0 ≤ t → t ≤ r → Dist r s (i*h r+(r+1)*b r+t)
| be (i t : ℤ) : 0 ≤ i → i ≤ r+1 → 0 ≤ t → t ≤ r → Dist r s (i*a r+s*h r+(r+1)*b r+t)

variable {r s : ℤ}
/-- The successor transformations follow Saarela and Vanhatalo, Theorem 18. -/
private theorem cd_next (hr : 1 ≤ r) (i j : ℤ) (hi : 0 ≤ i) (hi' : i ≤ s)
    (hj : 0 ≤ j) (hj' : j ≤ r+1) : Dist r s (i*h r+j*b r+1) := by
  by_cases e : j = r+1
  · subst j
    exact .ce i 1 hi hi' (by omega) hr
  by_cases e' : j = r
  · subst j
    convert Dist.ac (r:=r) (s:=s) r i (by omega) le_rfl hi hi' using 1 <;> unfold v a b h <;> ring
  by_cases e'' : i=0
  · subst i
    simpa using Dist.de (r:=r) (s:=s) j 1 hj hj' (by omega) hr
  · convert Dist.cd (r:=r) (s:=s) (i-1) (j+2) (by omega) (by omega) (by omega) (by omega) using 1 <;> unfold h b <;> ring

private theorem bd_next (hr : 1 ≤ r) (hs : 0 ≤ s) (i j : ℤ) (hi : 0 ≤ i) (hi' : i ≤ r+1)
    (hj : 0 ≤ j) (hj' : j ≤ r+1) : Dist r s (i*a r+s*h r+j*b r+1) := by
  by_cases e : j = r+1
  · subst j
    exact .be i 1 hi hi' (by omega) hr
  by_cases e' : i=0
  · subst i
    simpa using cd_next hr s j hs le_rfl hj hj'
  · convert Dist.bd (r:=r) (s:=s) (i-1) (j+1) (by omega) (by omega) (by omega) (by omega) using 1 <;> unfold a b <;> ring

private theorem bc_next (hr : 1 ≤ r) (hs : 0 ≤ s) (i j : ℤ) (hi : 0 ≤ i) (hi' : i ≤ r+1)
    (hj : 0 ≤ j) (hj' : j ≤ s) : Dist r s (i*a r+j*h r+1) := by
  by_cases e : j=s
  · subst j
    simpa using bd_next hr hs i 0 hi hi' (by omega) (by omega)
  by_cases e' : i=0
  · subst i
    simpa using cd_next hr j 0 hj hj' (by omega) (by omega)
  by_cases e'' : i=1
  · subst i
    convert Dist.cd (r:=r) (s:=s) j 1 hj hj' (by omega) (by omega) using 1 <;> unfold a b <;> ring
  · convert Dist.bc (r:=r) (s:=s) (i-2) (j+1) (by omega) (by omega) (by omega) (by omega) using 1 <;> unfold a h <;> ring

private theorem be_last (hr : 1 ≤ r) (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ r) :
    Dist r s (i*a r+s*h r+(r+1)*b r+r+1) := by
  convert Dist.ad (r:=r) (s:=s) i (i+1) hi hi' (by omega) (by omega) using 1 <;> unfold w v a b <;> ring

private theorem ce_last (hr : 1 ≤ r) (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ s) :
    Dist r s (i*h r+(r+1)*b r+r+1) := by
  by_cases e : i=s
  · subst s
    simpa using be_last (s:=i) hr 0 (by omega) (by omega)
  · convert Dist.bc (r:=r) (s:=s) r (i+1) (by omega) (by omega) (by omega) (by omega) using 1 <;> unfold h b a <;> ring

theorem dist_succ (hr : 1 ≤ r) (hs : 0 ≤ s) {x : ℤ} (hx : Dist r s x) (hlt : x < len r s) :
    Dist r s (x+1) := by
  cases hx with
  | bc i j hi hi' hj hj' => exact bc_next hr hs i j hi hi' hj hj'
  | bd i j hi hi' hj hj' => exact bd_next hr hs i j hi hi' hj hj'
  | cd i j hi hi' hj hj' => exact cd_next hr i j hi hi' hj hj'
  | ab t i ht ht' hi hi' =>
    by_cases z : t=0
    · subst t
      simpa using bc_next hr hs i 0 hi hi' le_rfl hs
    · convert Dist.ab (r:=r) (s:=s) (t-1) i (by omega) (by omega) hi hi' using 1 <;> ring
  | ac t i ht ht' hi hi' =>
    by_cases z : t=0
    · subst t
      simpa [v] using bc_next hr hs (r+1) i (by omega) le_rfl hi hi'
    · convert Dist.ac (r:=r) (s:=s) (t-1) i (by omega) (by omega) hi hi' using 1 <;> ring
  | ad t i ht ht' hi hi' =>
    by_cases z : t=0
    · subst t
      simpa [w,v] using bd_next hr hs (r+1) i (by omega) le_rfl hi hi'
    · convert Dist.ad (r:=r) (s:=s) (t-1) i (by omega) (by omega) hi hi' using 1 <;> ring
  | de i t hi hi' ht ht' =>
    by_cases z : t=r
    · subst t
      by_cases e : i=r+1
      · subst i
        simpa using ce_last (r:=r) (s:=s) hr 0 le_rfl hs
      · convert Dist.ab (r:=r) (s:=s) (r-i) (i+1) (by omega) (by omega) (by omega) (by omega) using 1 <;> unfold a b <;> ring
    · convert Dist.de (r:=r) (s:=s) i (t+1) hi hi' (by omega) (by omega) using 1 <;> ring
  | ce i t hi hi' ht ht' =>
    by_cases z : t=r
    · subst t; exact ce_last hr i hi hi'
    · convert Dist.ce (r:=r) (s:=s) i (t+1) hi hi' (by omega) (by omega) using 1 <;> ring
  | be i t hi hi' ht ht' =>
    by_cases z : t=r
    · subst t
      have ne : i ≠ r+1 := by
        intro eq; subst i; exact (lt_irrefl _ hlt)
      exact be_last hr i hi (by omega)
    · convert Dist.be (r:=r) (s:=s) i (t+1) hi hi' (by omega) (by omega) using 1 <;> ring

theorem all_dist (hr : 1 ≤ r) (hs : 0 ≤ s) (d : ℕ) (hd : (d:ℤ) ≤ len r s) : Dist r s d := by
  induction d with
  | zero => simpa using Dist.bc (r:=r) (s:=s) 0 0 le_rfl (by omega) le_rfl hs
  | succ d ih =>
    push_cast at hd ⊢
    exact dist_succ hr hs (ih (by omega)) (by omega)

/-- Five arithmetic progressions, with each shared endpoint counted only once. -/
noncomputable def marks (r s : ℤ) : Finset ℤ :=
  Finset.Icc 0 r ∪ (Finset.Icc 1 (r+1)).image (fun i => i*a r) ∪
  (Finset.Icc 1 s).image (fun i => v r+i*h r) ∪
  (Finset.Icc 1 (r+1)).image (fun i => w r s+i*b r) ∪
  (Finset.Icc 1 r).image (fun i => u r s+i)
variable {r s : ℤ}

private theorem memA {i : ℤ} (h0 : 0 ≤ i) (hi : i ≤ r) : i ∈ marks r s := by
  simp only [marks, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_Icc.mpr ⟨h0,hi⟩))))

private theorem memB (hr : 1 ≤ r) {i : ℤ} (h0 : 0 ≤ i) (hi : i ≤ r+1) : i*a r ∈ marks r s := by
  by_cases z : i=0
  · subst i; simpa using memA (s:=s) (i:=0) le_rfl (by omega : 0 ≤ r)
  · simp only [marks,Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨by omega,hi⟩,rfl⟩))))

private theorem memC (hr : 1 ≤ r) {i : ℤ} (h0 : 0 ≤ i) (hi : i ≤ s) : v r+i*h r ∈ marks r s := by
  by_cases z : i=0
  · subst i; simpa [v] using memB (s:=s) hr (i:=r+1) (by omega) le_rfl
  · simp only [marks,Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨by omega,hi⟩,rfl⟩)))

private theorem memD (hr : 1 ≤ r) (hs : 0 ≤ s) {i : ℤ} (h0 : 0 ≤ i) (hi : i ≤ r+1) :
    w r s+i*b r ∈ marks r s := by
  by_cases z : i=0
  · subst i; simpa [w] using memC hr (i:=s) hs le_rfl
  · simp only [marks,Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨by omega,hi⟩,rfl⟩))

private theorem memE (hr : 1 ≤ r) (hs : 0 ≤ s) {i : ℤ} (h0 : 0 ≤ i) (hi : i ≤ r) :
    u r s+i ∈ marks r s := by
  by_cases z : i=0
  · subst i; simpa [u] using memD hr hs (i:=r+1) (by omega) le_rfl
  · simp only [marks,Finset.mem_union]
    exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨by omega,hi⟩,rfl⟩)

theorem endpoints (hr : 1 ≤ r) (hs : 0 ≤ s) {x : ℤ} (hx : Dist r s x) :
    ∃ p ∈ marks r s, ∃ q ∈ marks r s, p+x=q := by
  cases hx with
  | bc i j hi hi' hj hj' =>
    refine ⟨_,memB hr (i:=r+1-i) (by omega) (by omega),_,memC hr hj hj',?_⟩
    unfold v; ring
  | bd i j hi hi' hj hj' =>
    refine ⟨_,memB hr (i:=r+1-i) (by omega) (by omega),_,memD hr hs hj hj',?_⟩
    unfold w v; ring
  | cd i j hi hi' hj hj' =>
    refine ⟨_,memC hr (i:=s-i) (by omega) (by omega),_,memD hr hs hj hj',?_⟩
    unfold w; ring
  | ab t i ht ht' hi hi' => exact ⟨_,memA ht ht',_,memB hr hi hi',by ring⟩
  | ac t i ht ht' hi hi' => exact ⟨_,memA ht ht',_,memC hr hi hi',by ring⟩
  | ad t i ht ht' hi hi' => exact ⟨_,memA ht ht',_,memD hr hs hi hi',by ring⟩
  | de i t hi hi' ht ht' =>
    refine ⟨_,memD hr hs (i:=r+1-i) (by omega) (by omega),_,memE hr hs ht ht',?_⟩
    unfold u; ring
  | ce i t hi hi' ht ht' =>
    refine ⟨_,memC hr (i:=s-i) (by omega) (by omega),_,memE hr hs ht ht',?_⟩
    unfold u w; ring
  | be i t hi hi' ht ht' =>
    refine ⟨_,memB hr (i:=r+1-i) (by omega) (by omega),_,memE hr hs ht ht',?_⟩
    unfold u w v; ring

theorem marks_range (hr : 1 ≤ r) (hs : 0 ≤ s) {x : ℤ} (hx : x ∈ marks r s) : 0 ≤ x ∧ x ≤ len r s := by
  have ha : 0 ≤ a r := by unfold a; omega
  have hb : 0 ≤ b r := by unfold b; omega
  have hh : 0 ≤ h r := by unfold h; omega
  have hv : 0 ≤ v r := by unfold v; positivity
  have hw : 0 ≤ w r s := by unfold w; positivity
  have hu : 0 ≤ u r s := by unfold u; positivity
  have l0 : u r s ≤ len r s := by unfold len; omega
  have l1 : w r s ≤ u r s := by unfold u; nlinarith [mul_nonneg (by omega : 0 ≤ r+1) hb]
  have l2 : v r ≤ w r s := by unfold w; nlinarith [mul_nonneg hs hh]
  have l3 : r ≤ v r := by unfold v a; nlinarith [sq_nonneg r]
  simp only [marks,Finset.mem_union,Finset.mem_image,Finset.mem_Icc] at hx
  rcases hx with (((hx|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩
  · omega
  · have lo := mul_nonneg (by omega : 0 ≤ i) ha
    have up : i*a r ≤ v r := mul_le_mul_of_nonneg_right hi.2 ha
    omega
  · have lo := mul_nonneg (by omega : 0 ≤ i) hh
    have up := mul_le_mul_of_nonneg_right hi.2 hh
    unfold w at l1 l2
    omega
  · have lo := mul_nonneg (by omega : 0 ≤ i) hb
    have up := mul_le_mul_of_nonneg_right hi.2 hb
    unfold u at l0 l1
    omega
  · unfold len
    omega

theorem marks_card (r s : ℕ) : (marks r s).card ≤ 4*r+s+3 := by
  unfold marks
  have union_bound (p q : Finset ℤ) : (p ∪ q).card ≤ p.card + q.card := Finset.card_union_le p q
  calc
    _ ≤ _ := union_bound _ _
    _ ≤ _ := Nat.add_le_add (union_bound _ _) Finset.card_image_le
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add (union_bound _ _) Finset.card_image_le) _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (union_bound _ _) Finset.card_image_le) _) _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left Finset.card_image_le _) _) _) _
    _ = _ := by simp only [Int.card_Icc]; omega

def lengthNat (r s : ℕ) := (4*r+3)*(r+s+1)+r

theorem construct (r s : ℕ) (hr : 1 ≤ r) :
    ∃ M : Finset ℕ, IsComplete (lengthNat r s) M ∧ M.card ≤ 4*r+s+3 := by
  have hr' : (1:ℤ) ≤ r := by exact_mod_cast hr
  have hs' : (0:ℤ) ≤ s := by positivity
  have hl : (lengthNat r s : ℤ) = len r s := by
    unfold lengthNat len u w v h b a; push_cast; ring
  refine ⟨(marks r s).image Int.toNat, ⟨?_,?_,?_,?_⟩, Finset.card_image_le.trans (marks_card r s)⟩
  · exact Finset.mem_image.mpr ⟨0,memA le_rfl (by omega),rfl⟩
  · refine Finset.mem_image.mpr ⟨len r s, memE hr' hs' (i:=r) (by omega) le_rfl,?_⟩
    rw [←hl, Int.toNat_natCast]
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    have := marks_range hr' hs' hp
    omega
  · intro d hd
    have hd' : (d : ℤ) ≤ len r s := by rw [←hl]; exact_mod_cast (Finset.mem_Icc.mp hd).2
    obtain ⟨p,hp,q,hq,he⟩ := endpoints hr' hs' (all_dist hr' hs' d hd')
    have pp := (marks_range hr' hs' hp).1
    have qq := (marks_range hr' hs' hq).1
    exact ⟨p.toNat,Finset.mem_image.mpr ⟨p,hp,rfl⟩,q.toNat,Finset.mem_image.mpr ⟨q,hq,rfl⟩,by omega⟩

end WichmannLowerBound

theorem OMA.solution : OMA.R_oeis_a395909_R1.H1 := by
  intro r s hr
  exact WichmannLowerBound.construct r s hr
