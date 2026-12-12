import OMAStatements.S_mo_514938

/-!
The rectangle of normal monomials is due to @strickvl (problem desk,
2026-11-29). Its mixed-radix index gives a direct uniqueness proof.
Write a=A+2 and b=B+2, so d=A*B+A+B.
-/
namespace OMA.R_mo_514938_R1
open OMA.S_mo_514938

private abbrev frob (A B : ℕ) := A*B+A+B
private def Box (A B i j : ℕ) : Prop := i ≤ B ∧ j ≤ A ∧ i+j < A+B

private theorem normalize {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (i j l : ℕ) :
    ∃ x y t : ℕ, Box A B x y ∧ x+y+t ≤ i+j+l ∧
      (A+2)*x+(B+2)*y+frob A B*t = (A+2)*i+(B+2)*j+frob A B*l := by
  by_cases hi : B < i
  · let u := i-(B+1)
    have hu : i = u+(B+1) := by dsimp [u]; omega
    obtain ⟨x,y,t,hxy,hlen,hw⟩ := normalize hA hB u (j+1) (l+1)
    exact ⟨x,y,t,hxy,by omega,hw.trans (by rw [hu]; unfold frob; ring)⟩
  by_cases hj : A < j
  · let v := j-(A+1)
    have hv : j = v+(A+1) := by dsimp [v]; omega
    obtain ⟨x,y,t,hxy,hlen,hw⟩ := normalize hA hB (i+1) v (l+1)
    exact ⟨x,y,t,hxy,by omega,hw.trans (by rw [hv]; unfold frob; ring)⟩
  by_cases hcorner : i+j < A+B
  · exact ⟨i,j,l,⟨by omega,by omega,hcorner⟩,le_rfl,rfl⟩
  · obtain rfl : i = B := by omega
    obtain rfl : j = A := by omega
    exact ⟨0,0,l+2,⟨by omega,by omega,by omega⟩,by omega,by unfold frob; ring⟩
termination_by i+j
decreasing_by all_goals omega

private theorem box_rank_lt {A B i j : ℕ} (h : Box A B i j) :
    i+(B+1)*j < frob A B := by
  rcases h with ⟨hi,hj,hs⟩
  unfold frob
  by_cases hj' : j = A
  · subst j; nlinarith
  · have := Nat.mul_le_mul_left (B+1) (show j+1 ≤ A by omega)
    nlinarith

private theorem box_unique {A B i j t x y u : ℕ}
    (hc : (A+2).Coprime (B+2)) (dp : 0 < frob A B)
    (h : Box A B i j) (h' : Box A B x y)
    (he : (A+2)*i+(B+2)*j+frob A B*t = (A+2)*x+(B+2)*y+frob A B*u) :
    i=x ∧ j=y ∧ t=u := by
  let d := frob A B
  have eqB : d+(B+2) = (A+2)*(B+1) := by dsimp [d,frob]; ring
  have cd : d.Coprime (A+2) := by
    let g := d.gcd (A+2)
    have hdg : g ∣ d := Nat.gcd_dvd_left ..
    have hag : g ∣ A+2 := Nat.gcd_dvd_right ..
    have hsum : g ∣ d+(B+2) := eqB ▸ dvd_mul_of_dvd_left hag _
    have hbg : g ∣ B+2 := (Nat.dvd_add_right hdg).mp hsum
    exact Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hag hbg : g ∣ 1)
  have code (v w r : ℕ) :
      (A+2)*(v+(B+1)*w) ≡ (A+2)*v+(B+2)*w+frob A B*r [MOD d] := by
    calc
      _ = (A+2)*v+(B+2)*w+d*w := by dsimp [d,frob]; ring
      _ ≡ (A+2)*v+(B+2)*w [MOD d] := by simp
      _ ≡ _ [MOD d] := by change _ ≡ _ + d*r [MOD d]; simp
  have heq := (code i j t).trans (he ▸ (code x y u).symm)
  have rank := (Nat.ModEq.cancel_left_of_coprime cd heq).eq_of_lt_of_lt
    (box_rank_lt h) (box_rank_lt h')
  have ri := congrArg (· % (B+1)) rank
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show i < B+1 from Nat.lt_succ_of_le h.1),
    Nat.mod_eq_of_lt (show x < B+1 from Nat.lt_succ_of_le h'.1)] at ri
  subst x
  have rj : j=y := by exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B+1) (Nat.add_left_cancel rank)
  subst y
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left dp (Nat.add_left_cancel he)⟩

private theorem weight_nf {A B k z : ℕ} (hA : 0 < A) (hB : 0 < B)
    (h : Weight (A+2) (B+2) (frob A B) k z) :
    ∃ i j t : ℕ, Box A B i j ∧ i+j+t ≤ k ∧ z = (A+2)*i+(B+2)*j+frob A B*t := by
  obtain ⟨x,y,l,hlen,hz⟩ := h
  obtain ⟨i,j,t,hbox,hh,he⟩ := normalize hA hB x y l
  exact ⟨i,j,t,hbox,hh.trans hlen,hz.trans he.symm⟩

private theorem cancellation_all {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hc : (A+2).Coprime (B+2)) :
    Cancellation (A+2) (B+2) (frob A B) := by
  have dp : 0 < frob A B := by unfold frob; omega
  intro k z h h'
  obtain ⟨i,j,t,hb,_,he⟩ := weight_nf hA hB h
  obtain ⟨x,y,u,hb',hlen,he'⟩ := weight_nf hA hB h'
  have heq : (A+2)*i+(B+2)*j+frob A B*(t+1) =
      (A+2)*x+(B+2)*y+frob A B*u := by rw [Nat.mul_succ,← Nat.add_assoc,← he,he']
  obtain ⟨rfl,rfl,hu⟩ := box_unique hc dp hb hb' heq
  exact ⟨k-1,by omega,i,j,t,by omega,he⟩

private theorem survives_iff {A B k z : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hc : (A+2).Coprime (B+2)) :
    Survives (A+2) (B+2) (frob A B) k z ↔
      ∃ i j : ℕ, Box A B i j ∧ k = i+j ∧ z = (A+2)*i+(B+2)*j := by
  have dp : 0 < frob A B := by unfold frob; omega
  constructor
  · rintro ⟨hw,hn⟩
    obtain ⟨i,j,t,hbox,hlen,hz⟩ := weight_nf hA hB hw
    cases t with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero] at hz hlen
      refine ⟨i,j,hbox,?_,hz⟩
      by_contra hne
      exact hn ⟨k-1,by omega,Or.inl ⟨i,j,0,by omega,by simpa using hz⟩⟩
    | succ t =>
      exfalso
      refine hn ⟨k-1,by omega,Or.inr ⟨(A+2)*i+(B+2)*j+frob A B*t,?_,i,j,t,by omega,rfl⟩⟩
      simp only [hz,Nat.mul_succ,Nat.add_assoc]
  · rintro ⟨i,j,hbox,rfl,rfl⟩
    refine ⟨⟨i,j,0,by omega,by simp⟩,?_⟩
    rintro ⟨l,hl,hw | ⟨v,hv,hw⟩⟩
    · obtain ⟨x,y,t,hb,hlen,hz⟩ := weight_nf hA hB hw
      obtain ⟨rfl,rfl,ht⟩ := box_unique (t := 0) hc dp hbox hb (by simpa using hz)
      omega
    · obtain ⟨x,y,t,hb,_,hz⟩ := weight_nf hA hB hw
      have heq : (A+2)*i+(B+2)*j+frob A B*0 =
        (A+2)*x+(B+2)*y+frob A B*(t+1) := by simpa [Nat.mul_succ,Nat.add_assoc,hz] using hv
      have ht := (box_unique hc dp hbox hb heq).2.2
      omega

private theorem max_degree {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hc : (A+2).Coprime (B+2)) :
    IsGreatest {k : ℕ | ∃ z, Survives (A+2) (B+2) (frob A B) k z} (A+B-1) := by
  constructor
  · refine ⟨_,(survives_iff hA hB hc).2 ⟨B,A-1,⟨by omega,by omega,by omega⟩,by omega,rfl⟩⟩
  · rintro k ⟨z,hz⟩
    obtain ⟨i,j,⟨_,_,hij⟩,rfl,_⟩ := (survives_iff hA hB hc).1 hz
    omega

/-- The Apéry set consists exactly of the weights in the rectangle with its top corner removed. -/
private theorem apery_iff {A B z : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hc : (A+2).Coprime (B+2)) :
    (InSemigroup (A+2) (B+2) (frob A B) z ∧
      ¬ ∃ u, z = u+frob A B ∧ InSemigroup (A+2) (B+2) (frob A B) u) ↔
    ∃ i j : ℕ, Box A B i j ∧ z = (A+2)*i+(B+2)*j := by
  have dp : 0 < frob A B := by unfold frob; omega
  constructor
  · rintro ⟨⟨x,y,l,he⟩,hmin⟩
    obtain ⟨i,j,t,hbox,_,hz⟩ := normalize hA hB x y l
    replace he := he.trans hz.symm
    cases t with
    | zero => exact ⟨i,j,hbox,by simpa using he⟩
    | succ t =>
      exact False.elim (hmin ⟨_,by simpa [Nat.mul_succ,Nat.add_assoc] using he,
        i,j,t,rfl⟩)
  · rintro ⟨i,j,hi,rfl⟩
    refine ⟨⟨i,j,0,by simp⟩,?_⟩
    rintro ⟨u,hu,x,y,l,hz⟩
    obtain ⟨s,q,t,hq,_,h⟩ := normalize hA hB x y l
    have z_eq := hz.trans h.symm
    have he : (A+2)*i+(B+2)*j+frob A B*0 = (A+2)*s+(B+2)*q+frob A B*(t+1) := by
      simpa [z_eq,Nat.mul_succ,Nat.add_assoc] using hu
    have := (box_unique hc dp hi hq he).2.2
    omega

private theorem frobenius_not_represented {a b d : ℕ} (hb : 0 < b) (hc : a.Coprime b) (hd : d+a+b = a*b) (i j : ℕ) :
    a*i+b*j ≠ d := by
  intro he
  have heq : a*(i+1)+b*(j+1) = a*b := by nlinarith
  have hdvd : b ∣ a*(i+1) := (Nat.dvd_add_left (dvd_mul_right b (j+1))).mp
    (heq ▸ dvd_mul_left b a)
  have hle := Nat.le_of_dvd (Nat.succ_pos _) (hc.symm.dvd_of_dvd_mul_left hdvd)
  have hmul : a*b ≤ a*(i+1) := Nat.mul_le_mul_left a hle
  have hp : 0 < b*(j+1) := Nat.mul_pos hb (by omega)
  omega

/-- In the central interval of radius b about the Frobenius number, every
integer outside the single residue -b modulo a is an Apéry weight. -/
theorem central_window {a b d p : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b)
    (hd : d+a+b = a*b) (hbd : b < d) (hl : d < p+b) (hr : p < d+b)
    (hres : ¬ a ∣ p+b) :
    InSemigroup a b d p ∧ ¬ ∃ u, p = u+d ∧ InSemigroup a b d u := by
  have hprod : a.pred*b.pred = d+1 := by
    obtain ⟨aa,rfl⟩ : ∃ aa, a=aa+1 := ⟨a-1,by omega⟩
    obtain ⟨bb,rfl⟩ : ∃ bb, b=bb+1 := ⟨b-1,by omega⟩
    simp only [Nat.pred_succ]
    nlinarith
  have above (w : ℕ) (hw : d < w) : ∃ i j : ℕ, a*i+b*j=w := by
    obtain ⟨i,j,h⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le a b w
      (by simp [hc.gcd_eq_one]) (by omega)
    exact ⟨i,j,by simpa only [Nat.mul_comm] using h⟩
  constructor
  · obtain ⟨i,j,h⟩ := above (p+b) hl
    cases j with
    | zero =>
      simp at h
      exact False.elim (hres ⟨i,h.symm⟩)
    | succ j =>
      refine ⟨i,j,0,?_⟩
      simp only [Nat.mul_succ] at h
      simp only [Nat.mul_zero,Nat.add_zero]
      omega
  · rintro ⟨u,hp,i,j,l,hu⟩
    have hub : u < b := by omega
    have hj : j = 0 := by
      by_contra! hj
      have h := Nat.mul_le_mul_left b (show 1 ≤ j by omega)
      simp only [Nat.mul_one] at h
      omega
    have ht : l = 0 := by
      by_contra! ht
      have h := Nat.mul_le_mul_left d (show 1 ≤ l by omega)
      simp only [Nat.mul_one] at h
      omega
    simp [hj,ht] at hu
    have hsum0 : a + (d+b) = a*b := by omega
    have hdiv : a ∣ a+(d+b) := hsum0 ▸ dvd_mul_right a b
    have hsum : a ∣ d+b := (Nat.dvd_add_right (dvd_refl a)).mp hdiv
    exact hres (by rw [hp,Nat.add_assoc,hu]; exact dvd_add (dvd_mul_right a i) hsum)

/-- The excluded residue is sharp as well. This gives a primality search in an
ordinary interval with one residue class removed. -/
theorem central_window_iff {a b d p : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b)
    (hd : d+a+b = a*b) (hbd : b < d) (hl : d < p+b) (hr : p < d+b) :
    (InSemigroup a b d p ∧ ¬ ∃ u, p = u+d ∧ InSemigroup a b d u) ↔ ¬ a ∣ p+b := by
  refine ⟨?_,central_window ha hab hc hd hbd hl hr⟩
  rintro ⟨⟨i,j,l,hw⟩,hmin⟩ hdiv
  have hsum : a ∣ d+b := (Nat.dvd_add_right (dvd_refl a)).mp
    (show a ∣ a+(d+b) from (show a+(d+b) = a*b by omega) ▸ dvd_mul_right a b)
  by_cases hpd : d ≤ p
  · have ht : a ∣ p-d := by simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hdiv hsum
    obtain ⟨t,ht⟩ := ht
    exact hmin ⟨a*t,by omega,t,0,0,by simp⟩
  · have ht : a ∣ d-p := by simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hsum hdiv
    obtain ⟨t,ht⟩ := ht
    have hl0 : l=0 := by
      by_contra! h
      have h' : d*1 ≤ d*l := Nat.mul_le_mul_left d (by omega)
      simp only [Nat.mul_one] at h'
      omega
    simp only [hl0,Nat.mul_zero,Nat.add_zero] at hw
    apply frobenius_not_represented (by omega : 0 < b) hc hd (i+t) j
    rw [Nat.mul_add]
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem small_prime :
    ∀ a : Fin 65, ∀ b : Fin 65, 3 ≤ a.val → a.val < b.val → a.val.Coprime b.val →
      ¬ a.val.Prime → ¬ b.val.Prime →
      ∃ i : Fin 10, (b.val + a.val*i.val).Prime ∧ b.val+a.val*i.val ≤ a.val*b.val-a.val-b.val := by
  decide

private theorem of_apery_prime
    (h : ∀ a b d : ℕ, 3 ≤ a → a < b → a.Coprime b → d+a+b=a*b → b < d →
      ∃ p, p.Prime ∧ InSemigroup a b d p ∧ ¬ ∃ u, p = u+d ∧ InSemigroup a b d u) :
    type_of% @OMA.S_mo_514938.main := by
  intro a b ha hab hc
  dsimp only
  intro hbd
  have h3 : 3 ≤ a := by
    by_contra! h
    obtain rfl : a = 2 := by omega
    omega
  obtain ⟨A,rfl⟩ : ∃ A, a = A+2 := ⟨a-2,by omega⟩
  obtain ⟨B,rfl⟩ : ∃ B, b = B+2 := ⟨b-2,by omega⟩
  have hA : 0 < A := by omega
  have hB : 0 < B := by omega
  have hd : (A+2)*(B+2)-(A+2)-(B+2) = frob A B := by
    have h : (A+2)*(B+2) = frob A B+(A+2)+(B+2) := by unfold frob; ring
    omega
  rw [hd] at hbd ⊢
  refine ⟨by simp [cancellation_all hA hB hc,hA.ne'],
    ?_,?_⟩
  · convert max_degree hA hB hc using 1; omega
  exact h _ _ _ h3 hab hc (by unfold frob; ring) hbd

private theorem from_represented_prime {a b d : ℕ} (hb : 0 < b) (hc : a.Coprime b)
    (hd : d+a+b=a*b) (h : ∃ i j : ℕ, (a*i+b*j).Prime ∧ a*i+b*j ≤ d) :
    ∃ p, p.Prime ∧ InSemigroup a b d p ∧ ¬ ∃ u, p = u+d ∧ InSemigroup a b d u := by
  obtain ⟨i,j,hp,hle⟩ := h
  have hne := frobenius_not_represented hb hc hd i j
  exact ⟨_,hp,⟨i,j,0,by simp⟩,by rintro ⟨u,hu,_⟩; omega⟩

/-- Dai, Ding and Wang, arXiv:2411.09446, Theorem 1, implies the whole
catalogue statement directly. The arithmetic theorem is an explicit input. -/
theorem of_frobenius_prime
    (h : ∀ a b : ℕ, 3 ≤ a → a < b → a.Coprime b →
      ∃ i j : ℕ, (a*i+b*j).Prime ∧ a*i+b*j ≤ a*b-a-b) :
    type_of% @OMA.S_mo_514938.main := by
  apply of_apery_prime
  intro a b d ha hab hc hd _
  have heq : a*b-a-b = d := by omega
  exact from_represented_prime (by omega) hc hd (heq ▸ h a b ha hab hc)

/-- Single residue-class estimate in the small-modulus, large-second-generator range.
The arithmetic progression is b modulo a, as in Cases I and IV of Dai–Ding–Wang. -/
def H1 : Prop := ∀ a b : ℕ, 3 ≤ a → a < b → a.Coprime b →
  ¬ a.Prime → ¬ b.Prime → a+34 ≤ b.log2 →
  (∀ p : ℕ, p.Prime → a*b-a-b < p+b → p < a*b-a-b+b → a ∣ p+b) →
  ∃ i : ℕ, (b+a*i).Prime ∧ b+a*i ≤ a*b-a-b

/-- For the complementary range, only a prime below the Frobenius bound is needed.
This is a restricted instance of Dai–Ding–Wang, Theorem 1. -/
def H2 : Prop := ∀ a b : ℕ, 3 ≤ a → a < b → a.Coprime b →
  ¬ a.Prime → ¬ b.Prime → b.log2 < a+34 → 64 < b →
  (∀ p : ℕ, p.Prime → a*b-a-b < p+b → p < a*b-a-b+b → a ∣ p+b) →
  ∃ i j : ℕ, (a*i+b*j).Prime ∧ a*i+b*j ≤ a*b-a-b

theorem main : H1 → H2 → type_of% @OMA.S_mo_514938.main := by
  intro h₁ h₂
  apply of_apery_prime
  intro a b d ha hab hc hd hbd
  have heq : a*b-a-b = d := by omega
  by_cases hw : ∃ p : ℕ, p.Prime ∧ d < p+b ∧ p < d+b ∧ ¬a ∣ p+b
  · obtain ⟨p,hp,hl,hr,hn⟩ := hw
    exact ⟨p,hp,central_window (by omega) hab hc hd hbd hl hr hn⟩
  push Not at hw
  rw [← heq] at hw
  apply from_represented_prime (by omega) hc hd
  rw [← heq]
  have hb : b ≤ a*b-a-b := by omega
  by_cases hp : a.Prime
  · exact ⟨1,0,by simpa using hp,by simp; omega⟩
  by_cases hq : b.Prime
  · exact ⟨0,1,by simpa using hq,by simpa using hb⟩
  by_cases hsmall : b ≤ 64
  · obtain ⟨i,hi⟩ := small_prime ⟨a,by omega⟩ ⟨b,by omega⟩ ha hab hc hp hq
    exact ⟨i,1,by simpa [Nat.add_comm] using hi.1,by simpa [Nat.add_comm] using hi.2⟩
  by_cases hskew : a+34 ≤ b.log2
  · obtain ⟨i,hi,hi'⟩ := h₁ _ _ ha hab hc hp hq hskew hw
    exact ⟨i,1,by simpa [Nat.add_comm] using hi,by simpa [Nat.add_comm] using hi'⟩
  · exact h₂ _ _ ha hab hc hp hq (by omega) (by omega) hw

end OMA.R_mo_514938_R1
