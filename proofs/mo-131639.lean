import OMAStatements.S_mo_131639
import Mathlib

-- Problem: mo-131639
-- Upstream: https://mathoverflow.net/questions/131639
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_131639
open OMA.S_mo_131639

variable {R : Type} [CommRing R]

theorem ideal_zero (G : BigradedAlg R)
    (gs : List (Σ p : Nat × Nat, G.Piece p.1 p.2)) (n m : Nat) :
    InHomogIdeal G gs n m (G.zero n m) := by
  induction gs with
  | nil => rfl
  | cons a gs ih =>
    obtain ⟨⟨ng,mg⟩,g⟩ := a
    exact Or.inl ih

theorem ideal_mono (G : BigradedAlg R)
    (gs hs : List (Σ p : Nat × Nat, G.Piece p.1 p.2))
    (h : gs.Sublist hs) {n m : Nat} {x : G.Piece n m}
    (hx : InHomogIdeal G gs n m x) : InHomogIdeal G hs n m x := by
  induction h generalizing x with
  | slnil => exact hx
  | cons a h ih =>
    obtain ⟨⟨ng,mg⟩,g⟩ := a
    exact Or.inl (ih hx)
  | cons_cons a h ih =>
    obtain ⟨⟨ng,mg⟩,g⟩ := a
    rcases hx with hx | ⟨n',m',hn,hm,c,r,hr,hx⟩
    · exact Or.inl (ih hx)
    · exact Or.inr ⟨n',m',hn,hm,c,r,ih hr,hx⟩

theorem slope_bound (G : BigradedAlg R) (hv : IsValidBigradedAlg G)
    (gs : List (Σ p : Nat × Nat, G.Piece p.1 p.2))
    (n0 m0 : Nat)
    (hg : ∀ a ∈ gs, 1 ≤ a.1.1 ∧ a.1.2 * n0 ≤ m0 * a.1.1)
    (hall : ∀ n m, 1 ≤ n → ∀ x : G.Piece n m, InHomogIdeal G gs n m x) :
    ∀ n m, HasNonzeroPiece G n m → m * n0 ≤ m0 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hx
    obtain ⟨x,hx⟩ := hx
    by_cases hn : n = 0
    · subst n
      have : m = 0 := by
        by_contra h
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
        exact hx (hv.2.2.2.2 k x)
      subst m
      simp
    have aux : ∀ ls : List (Σ p : Nat × Nat, G.Piece p.1 p.2),
        (∀ a ∈ ls, 1 ≤ a.1.1 ∧ a.1.2 * n0 ≤ m0 * a.1.1) →
        ∀ x : G.Piece n m, InHomogIdeal G ls n m x →
        x ≠ G.zero n m → m * n0 ≤ m0 * n := by
      intro ls
      induction ls with
      | nil => intro _ x h hx; exact (hx h).elim
      | cons a ls il =>
        obtain ⟨⟨ng,mg⟩,g⟩ := a
        intro hh x h hx
        have ht : ∀ a ∈ ls, 1 ≤ a.1.1 ∧ a.1.2 * n0 ≤ m0 * a.1.1 :=
          fun a ha => hh a (List.mem_cons_of_mem _ ha)
        rcases h with h | ⟨n',m',he,hf,c,r,hr,hx'⟩
        · exact il ht x h hx
        · by_cases hzr : r = G.zero n m
          · have hgen := hh ⟨(ng,mg),g⟩ (by simp)
            change 1 ≤ ng ∧ mg * n0 ≤ m0 * ng at hgen
            have hc : c ≠ G.zero n' m' := by
              intro hc
              subst c
              have hz : (he ▸ hf ▸ G.zero (n'+ng) (m'+mg) : G.Piece n m) = G.zero n m := by
                cases he
                cases hf
                rfl
              rw [hx', hzr, hv.1, hv.2.2.2.1, hz] at hx
              exact hx rfl
            have hlt : n' < n := by omega
            have hcb := ih n' hlt m' ⟨c,hc⟩
            rw [← he, ← hf, Nat.add_mul, Nat.mul_add]
            exact Nat.add_le_add hcb hgen.2
          · exact il ht r hr hzr
    exact aux gs hg x (hall n m (by omega) x) hx

theorem max_slope_list (G : BigradedAlg R)
    (gs : List (Σ p : Nat × Nat, G.Piece p.1 p.2))
    (hne : gs ≠ [])
    (hg : ∀ a ∈ gs, 1 ≤ a.1.1) :
    ∃ a ∈ gs, ∀ b ∈ gs, b.1.2 * a.1.1 ≤ a.1.2 * b.1.1 := by
  induction gs with
  | nil => contradiction
  | cons a gs ih =>
    by_cases h : gs = []
    · subst gs
      exact ⟨a, by simp, by simp⟩
    obtain ⟨b,hb,hmax⟩ := ih h (fun c hc => hg c (List.mem_cons_of_mem _ hc))
    by_cases hab : a.1.2 * b.1.1 ≤ b.1.2 * a.1.1
    · refine ⟨b,List.mem_cons_of_mem _ hb,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab
      · exact hmax c hc
    · refine ⟨a,by simp,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rfl
      have hbc := hmax c hc
      have hbp := hg b (List.mem_cons_of_mem _ hb)
      have h1 : (c.1.2 * a.1.1) * b.1.1 ≤ (a.1.2 * c.1.1) * b.1.1 := by
        calc
          _ = (c.1.2 * b.1.1) * a.1.1 := by ring
          _ ≤ (b.1.2 * c.1.1) * a.1.1 := Nat.mul_le_mul_right _ hbc
          _ = (b.1.2 * a.1.1) * c.1.1 := by ring
          _ ≤ (a.1.2 * b.1.1) * c.1.1 := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right h1 (by omega)

theorem slope_attain (G : BigradedAlg R) (hv : IsValidBigradedAlg G)
    (hf : HasFinGenIrrelIdeal G) (hne : ∃ n m, 1 ≤ n ∧ HasNonzeroPiece G n m) :
    ∃ n0 m0, 1 ≤ n0 ∧ HasNonzeroPiece G n0 m0 ∧
        ∀ n m, 1 ≤ n → HasNonzeroPiece G n m → m * n0 ≤ m0 * n := by
  obtain ⟨gs,hg,hall⟩ := hf
  have hn : gs ≠ [] := by
    rintro rfl
    obtain ⟨n,m,hn,x,hx⟩ := hne
    exact hx (hall n m hn x)
  obtain ⟨a,ha,hm⟩ := max_slope_list G gs hn (fun a ha => (hg a ha).1)
  exact ⟨a.1.1,a.1.2,(hg a ha).1,⟨a.2,(hg a ha).2⟩,
    fun n m _ h => slope_bound G hv gs a.1.1 a.1.2
      (fun c hc => ⟨(hg c hc).1,hm c hc⟩) hall n m h⟩

theorem slope_obstruct (G : BigradedAlg R) (d : Nat) (hv : IsValidBigradedAlg G)
    (hd : 1 ≤ d)
    (hu : ∀ n m, 1 ≤ n → d * n ≤ m → ¬ HasNonzeroPiece G n m)
    (hl : ∀ n, 1 ≤ n → HasNonzeroPiece G n (d * n - 1)) :
    ¬ HasFinGenIrrelIdeal G := by
  intro hf
  obtain ⟨n0,m0,hn0,hm0,hmax⟩ := slope_attain G hv hf ⟨1,d*1-1,by omega,hl 1 (by omega)⟩
  have hlt : m0 < d*n0 := by
    by_contra h
    exact hu n0 m0 hn0 (by omega) hm0
  let n := n0+1
  have hn : 1 ≤ n := by dsimp [n]; omega
  have h := hmax n (d*n-1) hn (hl n hn)
  have hdn : 1 ≤ d * n := Nat.mul_pos (by omega) (by omega)
  have he : d*n-1+1 = d*n := by omega
  have h1 : (m0+1)*n ≤ d*n0*n := Nat.mul_le_mul_right _ (by omega)
  have h2 : (d*n-1+1)*n0 = d*n*n0 := by rw [he]
  rw [Nat.add_mul] at h1 h2
  have h3 : d*n*n0 = d*n0*n := by ring
  dsimp [n] at h h1 h2 h3
  omega

end OMA.Aux_mo_131639

namespace OMA.Aux_mo_131639
open OMA.S_mo_131639

variable {R : Type} [CommRing R]

theorem ell_dim (d r n m : Nat) :
    (ellipticGrDim d r n m = 1 ↔ ellipticSupportBool d r n m = true) ∧
    (ellipticGrDim d r n m = 0 ↔ ellipticSupportBool d r n m = false) := by
  unfold ellipticGrDim ellipticH0 ellipticSupportBool
  by_cases hn : n = 0
  · subst n
    simp only [Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte, true_or, and_true]
    by_cases hm : m = 0 <;> simp [hm]
  · simp only [hn, false_or, ↓reduceIte]
    by_cases h : m+2 ≤ d*n
    · have h1 : m < d*n := by omega
      have h2 : m+1 < d*n := by omega
      simp [h,h1,h2,show d*n-m-(d*n-(m+1)) = 1 by omega]
    · by_cases he : m+1 = d*n
      · have h1 : m < d*n := by omega
        by_cases hr : r=0
        · subst r
          simp [h,he,h1,show d*n-m=1 by omega]
        · by_cases hd : r ∣ n
          · simp [h,he,h1,hr,hd,show 1 ≤ r by omega,show d*n-m=1 by omega]
          · simp [h,he,h1,hr,hd,show d*n-m=1 by omega]
      · have h1 : ¬ m < d*n := by omega
        have h2 : ¬ m+1 < d*n := by omega
        simp [h,he,h1,h2]

theorem ell_valid (R : Type) [CommRing R] (d r : Nat) :
    IsValidBigradedAlg (reesEllipticGrAlg R d r) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n m x
    change ReesEllipticPiece R d r n m at x
    change reesEllipticAdd x (reesEllipticZero R d r n m) = x
    by_cases h : ellipticSupportBool d r n m = true
    · simp [reesEllipticAdd,reesEllipticZero,h]
    · have e : ReesEllipticPiece R d r n m = PUnit := by simp [ReesEllipticPiece,h]
      exact (Equiv.cast e).injective (Subsingleton.elim _ _) 
  · intro n m x
    change ReesEllipticPiece R d r n m at x
    change reesEllipticAdd (reesEllipticZero R d r n m) x = x
    by_cases h : ellipticSupportBool d r n m = true
    · simp [reesEllipticAdd,reesEllipticZero,h]
    · have e : ReesEllipticPiece R d r n m = PUnit := by simp [ReesEllipticPiece,h]
      exact (Equiv.cast e).injective (Subsingleton.elim _ _)
  · intro n1 m1 n2 m2 x
    change reesEllipticMul x (reesEllipticZero R d r n2 m2) = reesEllipticZero R d r (n1+n2) (m1+m2)
    by_cases h1 : ellipticSupportBool d r n1 m1 = true <;>
      by_cases h2 : ellipticSupportBool d r n2 m2 = true <;>
      by_cases h12 : ellipticSupportBool d r (n1+n2) (m1+m2) = true <;>
      simp [reesEllipticMul,reesEllipticZero,h1,h2,h12]
  · intro n1 m1 n2 m2 y
    change reesEllipticMul (reesEllipticZero R d r n1 m1) y = reesEllipticZero R d r (n1+n2) (m1+m2)
    by_cases h1 : ellipticSupportBool d r n1 m1 = true <;>
      by_cases h2 : ellipticSupportBool d r n2 m2 = true <;>
      by_cases h12 : ellipticSupportBool d r (n1+n2) (m1+m2) = true <;>
      simp [reesEllipticMul,reesEllipticZero,h1,h2,h12]
  · intro m x
    change x = reesEllipticZero R d r 0 (m+1)
    have e : ReesEllipticPiece R d r 0 (m+1) = PUnit := by
      simp [ReesEllipticPiece,ellipticSupportBool]
    exact (Equiv.cast e).injective (Subsingleton.elim _ _)

omit [CommRing R] in
theorem ell_type {d r n m : Nat} (h : ellipticSupportBool d r n m = true) :
    ReesEllipticPiece R d r n m = R := by simp [ReesEllipticPiece,h]

def ell_one (R : Type) [CommRing R] (d r n m : Nat) : ReesEllipticPiece R d r n m :=
  if h : ellipticSupportBool d r n m = true then cast (ell_type h).symm (1 : R)
  else reesEllipticZero R d r n m

theorem ell_one_ne (hR : (1 : R) ≠ 0) {d r n m : Nat}
    (h : ellipticSupportBool d r n m = true) :
    ell_one R d r n m ≠ reesEllipticZero R d r n m := by
  intro he
  have he' := congrArg (cast (ell_type (R:=R) h)) he
  apply hR
  simpa [ell_one,reesEllipticZero,h] using he'

theorem ell_nonzero (hR : (1 : R) ≠ 0) {d r n m : Nat} :
    HasNonzeroPiece (reesEllipticGrAlg R d r) n m ↔ ellipticSupportBool d r n m = true := by
  constructor
  · rintro ⟨x,hx⟩
    by_contra h
    have e : ReesEllipticPiece R d r n m = PUnit := by simp [ReesEllipticPiece,h]
    exact hx ((Equiv.cast e).injective (Subsingleton.elim _ _))
  · intro h
    exact ⟨ell_one R d r n m,ell_one_ne hR h⟩

theorem ell_mul_one {d r n1 m1 n2 m2 : Nat}
    (h1 : ellipticSupportBool d r n1 m1 = true)
    (h2 : ellipticSupportBool d r n2 m2 = true)
    (h12 : ellipticSupportBool d r (n1+n2) (m1+m2) = true)
    (x : ReesEllipticPiece R d r (n1+n2) (m1+m2)) :
    ∃ c : ReesEllipticPiece R d r n1 m1,
      reesEllipticMul c (ell_one R d r n2 m2) = x := by
  refine ⟨cast (ell_type h1).symm (cast (ell_type h12) x),?_⟩
  simp [reesEllipticMul,ell_one,h1,h2,h12]

theorem ideal_single (G : BigradedAlg R) (hv : IsValidBigradedAlg G)
    (gs : List (Σ p : Nat × Nat, G.Piece p.1 p.2)) {n1 m1 n2 m2 : Nat}
    (c : G.Piece n1 m1) (g : G.Piece n2 m2)
    (hg : (⟨(n2,m2),g⟩ : Σ p : Nat × Nat,G.Piece p.1 p.2) ∈ gs) :
    InHomogIdeal G gs (n1+n2) (m1+m2) (G.mul c g) := by
  induction gs with
  | nil => simp at hg
  | cons a gs ih =>
    obtain ⟨⟨na,ma⟩,ga⟩ := a
    rcases List.mem_cons.mp hg with he | ht
    · cases he
      exact Or.inr ⟨n1,m1,rfl,rfl,c,G.zero _ _,ideal_zero G gs _ _,(hv.1 _).symm⟩
    · exact Or.inl (ih ht)

theorem ell_support_split (d r n m : Nat) (hd : 3 ≤ d) (hr : 1 ≤ r)
    (hn : 1 ≤ n) (h : ellipticSupportBool d r n m = true) :
    ∃ n1 m1 n2 m2 : Nat, n1+n2=n ∧ m1+m2=m ∧ 1 ≤ n2 ∧ n2 ≤ r ∧ m2 ≤ d*r ∧
      ellipticSupportBool d r n1 m1 = true ∧ ellipticSupportBool d r n2 m2 = true := by
  have hbound : m ≤ d*n := by
    unfold ellipticSupportBool at h
    split at h <;> try omega
    split at h <;> try omega
    split at h <;> try omega
    split at h <;> simp_all
  by_cases hl : n ≤ r
  · exact ⟨0,0,n,m,by omega,by omega,hn,hl,
      hbound.trans (Nat.mul_le_mul_left d hl),by simp [ellipticSupportBool],h⟩
  have hdn : d*n = d*(n-r)+d*r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : r ≤ n)]
  have hdr : 3 ≤ d*r := by
    calc
      3 ≤ d := hd
      _ = d*1 := by simp
      _ ≤ d*r := Nat.mul_le_mul_left d hr
  have hdrem : 3 ≤ d*(n-r) := by
    calc
      3 ≤ d := hd
      _ = d*1 := by simp
      _ ≤ d*(n-r) := Nat.mul_le_mul_left d (by omega)
  have hn' : n-r ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  by_cases hm : d*r ≤ m
  · refine ⟨n-r,m-d*r,r,d*r,by omega,by omega,hr,by omega,by omega,?_,?_⟩
    · have hdiv : r ∣ n-r ↔ r ∣ n := by
        have e : n-r+r=n := by omega
        constructor
        · intro hh
          rw [← e]
          exact dvd_add hh (dvd_refl r)
        · intro hh
          exact Nat.dvd_sub hh (dvd_refl r)
      unfold ellipticSupportBool at h ⊢
      simp only [hn0,hn',↓reduceIte] at h ⊢
      by_cases hh : m+2 ≤ d*n
      · rw [if_pos (by omega)]
      · by_cases he : m+1=d*n
        · have ha : ¬ (m-d*r+2 ≤ d*(n-r)) := by omega
          have hb : m-d*r+1=d*(n-r) := by omega
          simp only [hh, he, ↓reduceIte, decide_eq_true_eq] at h
          simp only [ha,hb,↓reduceIte,decide_eq_true_eq,hdiv]
          exact h
        · have hm' : m=d*n := by omega
          have hc : m-d*r=d*(n-r) := by omega
          simp [hm',hr] at h
          simp [hc,hdiv,hr,h]
    · simp [ellipticSupportBool,show r ≠ 0 by omega,hr]
  · let mg := min m (d*r-2)
    have hmg : mg+2 ≤ d*r := by dsimp [mg]; omega
    have hmg' : m-mg ≤ 1 := by dsimp [mg]; omega
    refine ⟨n-r,m-mg,r,mg,by omega,by dsimp [mg]; omega,hr,by omega,by omega,?_,?_⟩
    · simp [ellipticSupportBool,hn',show m-mg+2 ≤ d*(n-r) by omega]
    · simp [ellipticSupportBool,show r ≠ 0 by omega,hmg]

end OMA.Aux_mo_131639

namespace OMA.Aux_mo_131639
open OMA.S_mo_131639

variable {R : Type} [CommRing R]

def ell_gens (R : Type) [CommRing R] (d r : Nat) :
    List (Σ p : Nat × Nat, (reesEllipticGrAlg R d r).Piece p.1 p.2) :=
  (((List.range (r+1)).flatMap fun n => (List.range (d*r+1)).map fun m => (n,m)).filter
      fun p => decide (1 ≤ p.1) && ellipticSupportBool d r p.1 p.2).map
    fun p => ⟨p,ell_one R d r p.1 p.2⟩

theorem ell_fingen (hR : (1 : R) ≠ 0) (d r : Nat) (hd : 3 ≤ d) (hr : 1 ≤ r) :
    HasFinGenIrrelIdeal (reesEllipticGrAlg R d r) := by
  refine ⟨ell_gens R d r,?_,?_⟩
  · intro a ha
    unfold ell_gens at ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    have hh := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    exact ⟨hh.1,ell_one_ne hR hh.2⟩
  · intro n m hn x
    by_cases h : ellipticSupportBool d r n m = true
    · obtain ⟨n1,m1,n2,m2,he,hf,hn2,hn2',hm2,h1,h2⟩ := ell_support_split d r n m hd hr hn h
      subst n
      subst m
      obtain ⟨c,hc⟩ := ell_mul_one h1 h2 h x
      have hmemb : (⟨(n2,m2),ell_one R d r n2 m2⟩ :
           Σ p : Nat × Nat, (reesEllipticGrAlg R d r).Piece p.1 p.2) ∈ ell_gens R d r := by
        unfold ell_gens
        apply List.mem_map.mpr
        refine ⟨(n2,m2),?_,rfl⟩
        apply List.mem_filter.mpr
        refine ⟨?_,by simp [hn2,h2]⟩
        apply List.mem_flatMap.mpr
        exact ⟨n2,List.mem_range.mpr (by omega),
          List.mem_map.mpr ⟨m2,List.mem_range.mpr (by omega),rfl⟩⟩
      rw [← hc]
      exact ideal_single _ (ell_valid R d r) _ c _ hmemb
    · have e : ReesEllipticPiece R d r n m = PUnit := by simp [ReesEllipticPiece,h]
      have hx : x = (reesEllipticGrAlg R d r).zero n m :=
        (Equiv.cast e).injective (Subsingleton.elim _ _)
      rw [hx]
      exact ideal_zero _ _ _ _

theorem ell_not_fingen (hR : (1 : R) ≠ 0) (d : Nat) (hd : 3 ≤ d) :
    ¬ HasFinGenIrrelIdeal (reesEllipticGrAlg R d 0) := by
  apply slope_obstruct _ d (ell_valid R d 0) (by omega)
  · intro n m hn hm h
    have hh := (ell_nonzero hR).mp h
    simp [ellipticSupportBool,show n ≠ 0 by omega,
      show ¬ m+2 ≤ d*n by omega,show m+1 ≠ d*n by omega] at hh
  · intro n hn
    apply (ell_nonzero hR).mpr
    have hdn : 0 < d*n := Nat.mul_pos (by omega) (by omega)
    simp [ellipticSupportBool,show n ≠ 0 by omega,
      show ¬ d*n-1+2 ≤ d*n by omega,show d*n-1+1=d*n by omega]

end OMA.Aux_mo_131639

namespace OMA.Aux_mo_131639
open OMA.S_mo_131639

variable {R : Type} [CommRing R]

omit [CommRing R] in
theorem fold_const (ls : List Nat) (F : R → Nat → R)
    (h : ∀ a i, F a i = a) (a : R) : ls.foldl F a = a := by
  induction ls generalizing a with
  | nil => rfl
  | cons i ls ih => rw [List.foldl_cons,h,ih]

theorem bin_zero_left {m1 m2 : Nat} (g : Fin (m2+1) → R) :
    binPolyMul (fun _ : Fin (m1+1) => 0) g = fun _ => 0 := by
  funext k
  unfold binPolyMul
  apply fold_const
  intro a i
  split <;> simp

theorem bin_zero_right {m1 m2 : Nat} (f : Fin (m1+1) → R) :
    binPolyMul f (fun _ : Fin (m2+1) => 0) = fun _ => 0 := by
  funext k
  unfold binPolyMul
  apply fold_const
  intro a i
  split <;> simp

theorem v_valid (R : Type) [CommRing R] (d : Nat) :
    IsValidBigradedAlg (veronese2GrAlg R d) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n m x
    change Veronese2Piece R d n m at x
    change veronese2Add x (veronese2Zero R d n m) = x
    by_cases h : m ≤ d*n
    · simp [veronese2Add,veronese2Zero,h]
    · have e : Veronese2Piece R d n m = PUnit := by simp [Veronese2Piece,h]
      exact (Equiv.cast e).injective (Subsingleton.elim _ _)
  · intro n m x
    change Veronese2Piece R d n m at x
    change veronese2Add (veronese2Zero R d n m) x = x
    by_cases h : m ≤ d*n
    · simp [veronese2Add,veronese2Zero,h]
    · have e : Veronese2Piece R d n m = PUnit := by simp [Veronese2Piece,h]
      exact (Equiv.cast e).injective (Subsingleton.elim _ _)
  · intro n1 m1 n2 m2 x
    change veronese2Mul x (veronese2Zero R d n2 m2) = veronese2Zero R d (n1+n2) (m1+m2)
    by_cases h1 : m1 ≤ d*n1 <;>
      by_cases h2 : m2 ≤ d*n2 <;>
      by_cases h12 : m1+m2 ≤ d*(n1+n2) <;>
      simp [veronese2Mul,veronese2Zero,h1,h2,h12,bin_zero_right]
  · intro n1 m1 n2 m2 y
    change veronese2Mul (veronese2Zero R d n1 m1) y = veronese2Zero R d (n1+n2) (m1+m2)
    by_cases h1 : m1 ≤ d*n1 <;>
      by_cases h2 : m2 ≤ d*n2 <;>
      by_cases h12 : m1+m2 ≤ d*(n1+n2) <;>
      simp [veronese2Mul,veronese2Zero,h1,h2,h12,bin_zero_left]
  · intro m x
    have e : Veronese2Piece R d 0 (m+1) = PUnit := by simp [Veronese2Piece]
    exact (Equiv.cast e).injective (Subsingleton.elim _ _)

omit [CommRing R] in
theorem v_type {d n m : Nat} (h : m ≤ d*n) :
    Veronese2Piece R d n m = (Fin (m+1) → R) := by simp [Veronese2Piece,h]

def v_in {d n m : Nat} (h : m ≤ d*n) (f : Fin (m+1) → R) : Veronese2Piece R d n m :=
  cast (v_type h).symm f

def v_out {d n m : Nat} (h : m ≤ d*n) (x : Veronese2Piece R d n m) : Fin (m+1) → R :=
  cast (v_type h) x

omit [CommRing R] in
theorem v_in_out {d n m : Nat} (h : m ≤ d*n) (x : Veronese2Piece R d n m) :
    v_in h (v_out h x) = x := by simp [v_in,v_out]

omit [CommRing R] in
theorem v_out_in {d n m : Nat} (h : m ≤ d*n) (f : Fin (m+1) → R) :
    v_out h (v_in h f) = f := by simp [v_in,v_out]

theorem v_in_add {d n m : Nat} (h : m ≤ d*n) (f g : Fin (m+1) → R) :
    veronese2Add (v_in h f) (v_in h g) = v_in h (fun k => f k + g k) := by
  simp [veronese2Add,v_in,h]

theorem v_in_mul {d n1 m1 n2 m2 : Nat} (h1 : m1 ≤ d*n1) (h2 : m2 ≤ d*n2)
    (h12 : m1+m2 ≤ d*(n1+n2)) (f : Fin (m1+1) → R) (g : Fin (m2+1) → R) :
    veronese2Mul (v_in h1 f) (v_in h2 g) = v_in h12 (binPolyMul f g) := by
  simp [veronese2Mul,v_in,h1,h2,h12]

theorem v_in_zero {d n m : Nat} (h : m ≤ d*n) :
    v_in h (fun _ => (0 : R)) = veronese2Zero R d n m := by
  simp [v_in,veronese2Zero,h]

theorem v_nonzero (hR : (1 : R) ≠ 0) {d n m : Nat} :
    HasNonzeroPiece (veronese2GrAlg R d) n m ↔ m ≤ d*n := by
  constructor
  · rintro ⟨x,hx⟩
    by_contra h
    have e : Veronese2Piece R d n m = PUnit := by simp [Veronese2Piece,h]
    exact hx ((Equiv.cast e).injective (Subsingleton.elim _ _))
  · intro h
    refine ⟨v_in h (fun _ => 1),?_⟩
    intro he
    change v_in h (fun _ => 1) = veronese2Zero R d n m at he
    rw [← v_in_zero h] at he
    have h' := congrArg (v_out h) he
    rw [v_out_in,v_out_in] at h'
    exact hR (congrFun h' 0)

def delta (R : Type) [CommRing R] {m : Nat} (j : Fin (m+1)) : Fin (m+1) → R :=
  fun k => if k=j then 1 else 0

theorem fold_single (ls : List Nat) (hn : ls.Nodup) (t : Nat) (v a : R) :
    ls.foldl (fun b i => b + if i=t then v else 0) a =
      a + if t ∈ ls then v else 0 := by
  induction ls generalizing a with
  | nil => simp
  | cons i ls ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    rw [List.foldl_cons,ih hn]
    by_cases h : i=t
    · subst i
      simp [hi]
    · simp [h,Ne.symm h]

theorem bin_delta {m1 m2 : Nat} (f : Fin (m1+1) → R) (j : Fin (m2+1))
    (k : Fin (m1+m2+1)) :
    binPolyMul f (delta R j) k =
      if h : j.val ≤ k.val ∧ k.val-j.val ≤ m1 then f ⟨k.val-j.val,by omega⟩ else 0 := by
  unfold binPolyMul
  let t := k.val-j.val
  let v : R := if h : j.val ≤ k.val ∧ k.val-j.val ≤ m1 then f ⟨k.val-j.val,by omega⟩ else 0
  have he : (fun (acc : R) (i : Nat) =>
        if h : i ≤ m1 ∧ i ≤ k.val ∧ k.val-i ≤ m2 then
          acc + f ⟨i,Nat.lt_succ_of_le h.1⟩ * delta R j ⟨k.val-i,Nat.lt_succ_of_le h.2.2⟩
        else acc) = fun acc i => acc + if i=t then v else 0 := by
    funext acc i
    by_cases h : i ≤ m1 ∧ i ≤ k.val ∧ k.val-i ≤ m2
    · rw [dif_pos h]
      by_cases hj : k.val-i = j.val
      · have hit : i=t := by dsimp [t]; omega
        have hv : j.val ≤ k.val ∧ k.val-j.val ≤ m1 := by omega
        have hj' : (⟨k.val-i,Nat.lt_succ_of_le h.2.2⟩ : Fin (m2+1)) = j := Fin.ext hj
        rw [if_pos hit]
        unfold delta
        rw [if_pos hj',mul_one]
        dsimp [v]
        rw [dif_pos hv]
        congr 2
        exact Fin.ext (by dsimp [t] at hit; exact hit)
      · have hj' : (⟨k.val-i,Nat.lt_succ_of_le h.2.2⟩ : Fin (m2+1)) ≠ j :=
          fun e => hj (congrArg Fin.val e)
        by_cases hit : i=t
        · have hv : ¬ (j.val ≤ k.val ∧ k.val-j.val ≤ m1) := by dsimp [t] at hit; omega
          rw [if_pos hit]
          unfold delta
          rw [if_neg hj',mul_zero,add_zero]
          dsimp [v]
          rw [dif_neg hv,add_zero]
        · rw [if_neg hit]
          unfold delta
          rw [if_neg hj',mul_zero,add_zero]
    · rw [dif_neg h]
      by_cases hit : i=t
      · have hv : ¬ (j.val ≤ k.val ∧ k.val-j.val ≤ m1) := by dsimp [t] at hit; omega
        rw [if_pos hit]
        dsimp [v]
        rw [dif_neg hv,add_zero]
      · simp [hit]
  rw [he,fold_single _ List.nodup_range]
  by_cases hv : j.val ≤ k.val ∧ k.val-j.val ≤ m1
  · have ht : t ∈ List.range (m1+1) := List.mem_range.mpr (by dsimp [t]; omega)
    simp [ht,v,hv]
  · have hv' : v = 0 := dif_neg hv
    change 0 + (if t ∈ List.range (m1+1) then v else 0) = v
    rw [hv']
    simp

end OMA.Aux_mo_131639

namespace OMA.Aux_mo_131639
open OMA.S_mo_131639

variable {R : Type} [CommRing R]

def v_gen (R : Type) [CommRing R] (d mg : Nat) (hg : mg ≤ d*1)
    (j : Fin (mg+1)) : Σ p : Nat × Nat,(veronese2GrAlg R d).Piece p.1 p.2 :=
  ⟨(1,mg),v_in hg (delta R j)⟩

def v_group (R : Type) [CommRing R] (d : Nat) (mg : Fin (d+1)) :
    List (Σ p : Nat × Nat,(veronese2GrAlg R d).Piece p.1 p.2) :=
  (List.finRange (mg.val+1)).map (v_gen R d mg.val (by have := mg.isLt; omega))

def v_gens (R : Type) [CommRing R] (d : Nat) :
    List (Σ p : Nat × Nat,(veronese2GrAlg R d).Piece p.1 p.2) :=
  (List.finRange (d+1)).flatMap (v_group R d)

def pick (mg k : Nat) : Fin (mg+1) := ⟨min k mg,by omega⟩

theorem group_ideal (d n1 m1 mg : Nat) (h1 : m1 ≤ d*n1) (hg : mg ≤ d*1)
    (h12 : m1+mg ≤ d*(n1+1)) (f : Fin (m1+mg+1) → R)
    (ls : List (Fin (mg+1))) :
    InHomogIdeal (veronese2GrAlg R d) (ls.map (v_gen R d mg hg)) (n1+1) (m1+mg)
      (v_in h12 (fun k => if pick mg k.val ∈ ls then f k else 0)) := by
  induction ls with
  | nil =>
    simp only [List.not_mem_nil, if_false,List.map_nil]
    exact v_in_zero h12
  | cons j ls ih =>
    by_cases hj : j ∈ ls
    · have he : ∀ k : Fin (m1+mg+1), pick mg k.val ∈ j::ls ↔ pick mg k.val ∈ ls := by
        intro k
        simp only [List.mem_cons]
        constructor
        · rintro (h|h)
          · rwa [h]
          · exact h
        · exact Or.inr
      simp only [List.map_cons,he]
      exact Or.inl ih
    · let c : Fin (m1+1) → R := fun i =>
          if pick mg (i.val+j.val) = j then f ⟨i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩ else 0
      let rest : Fin (m1+mg+1) → R := fun k => if pick mg k.val ∈ ls then f k else 0
      have he : (fun k : Fin (m1+mg+1) => if pick mg k.val ∈ j::ls then f k else 0) =
          (fun k => binPolyMul c (delta R j) k + rest k) := by
        funext k
        rw [bin_delta]
        by_cases hp : pick mg k.val = j
        · have hp' : min k.val mg = j.val := congrArg Fin.val hp
          have hv : j.val ≤ k.val ∧ k.val-j.val ≤ m1 := by have := k.isLt; omega
          rw [dif_pos hv]
          have hsum : k.val-j.val+j.val = k.val := by omega
          simp only [c,rest,hsum,hp,hj,List.mem_cons,true_or,if_true,if_false,add_zero]
        · have hz : (if h : j.val ≤ k.val ∧ k.val-j.val ≤ m1 then c ⟨k.val-j.val,by omega⟩ else 0) = 0 := by
            split
            · rename_i hv
              have hsum : k.val-j.val+j.val=k.val := by omega
              simp only [c,hsum, hp, if_false]
            · rfl
          rw [hz,zero_add]
          simp only [rest,List.mem_cons,hp,false_or]
      rw [List.map_cons]
      apply Or.inr
      refine ⟨n1,m1,rfl,rfl,v_in h1 c,v_in h12 rest,ih,?_⟩
      change v_in h12 _ = veronese2Add (veronese2Mul (v_in h1 c) (v_in hg (delta R j))) (v_in h12 rest)
      rw [v_in_mul h1 hg h12,v_in_add,he]

theorem flat_group {α β : Type} (ls : List α) (F : α → List β) (a : α)
    (ha : a ∈ ls) : (F a).Sublist (ls.flatMap F) := by
  induction ls with
  | nil => simp at ha
  | cons b ls ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · exact List.sublist_append_left _ _
    · exact (ih ht).trans (List.sublist_append_right _ _)

theorem v_fingen (hR : (1 : R) ≠ 0) (d : Nat) :
    HasFinGenIrrelIdeal (veronese2GrAlg R d) := by
  refine ⟨v_gens R d,?_,?_⟩
  · intro a ha
    unfold v_gens at ha
    obtain ⟨mg,_,ha⟩ := List.mem_flatMap.mp ha
    unfold v_group at ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    refine ⟨by simp [v_gen],?_⟩
    intro he
    have hg : mg.val ≤ d*1 := by have := mg.isLt; omega
    change v_in hg (delta R j) = veronese2Zero R d 1 mg.val at he
    rw [← v_in_zero hg] at he
    have h' := congrArg (v_out hg) he
    rw [v_out_in,v_out_in] at h'
    have h'' := congrFun h' j
    exact hR (by simpa [delta] using h'')
  · intro n m hn x
    by_cases h : m ≤ d*n
    · let n1 := n-1
      let mg := min m d
      let m1 := m-mg
      have hne : n1+1=n := by dsimp [n1]; omega
      have hme : m1+mg=m := by dsimp [m1,mg]; omega
      have hm1 : m1 ≤ d*n1 := by
        have he : d*n = d*n1+d := by rw [← hne, Nat.mul_add, Nat.mul_one]
        dsimp [m1,mg]
        omega
      have hmg : mg ≤ d*1 := by dsimp [mg]; omega
      have h12 : m1+mg ≤ d*(n1+1) := by rwa [hne,hme]
      have hh : ∀ y : (veronese2GrAlg R d).Piece (n1+1) (m1+mg),
          InHomogIdeal (veronese2GrAlg R d) (v_gens R d) (n1+1) (m1+mg) y := by
        intro y
        change Veronese2Piece R d (n1+1) (m1+mg) at y
        have hi := group_ideal d n1 m1 mg hm1 hmg h12 (v_out h12 y) (List.finRange (mg+1))
        simp only [List.mem_finRange,if_true] at hi
        change InHomogIdeal (veronese2GrAlg R d) _ _ _ (v_in h12 (v_out h12 y)) at hi
        rw [v_in_out] at hi
        have hsub : (v_group R d ⟨mg,by omega⟩).Sublist (v_gens R d) := by
          unfold v_gens
          exact flat_group _ _ _ (List.mem_finRange _)
        exact ideal_mono _ _ _ hsub hi
      exact (hne ▸ hme ▸ hh) x
    · have e : Veronese2Piece R d n m = PUnit := by simp [Veronese2Piece,h]
      have hx : x = (veronese2GrAlg R d).zero n m := (Equiv.cast e).injective (Subsingleton.elim _ _)
      rw [hx]
      exact ideal_zero _ _ _ _

end OMA.Aux_mo_131639

open OMA.S_mo_131639 OMA.Aux_mo_131639 in
theorem OMA.solution : type_of% @OMA.S_mo_131639.main := by
  refine ⟨?_,?_,?_,ell_dim,?_,?_⟩
  · intro R _ G hv hf hne
    exact slope_attain G hv hf hne
  · intro R _ G d hv hd hu hl
    exact slope_obstruct G d hv hd hu hl
  · intro R _ d hR hd
    refine ⟨v_valid R d,v_fingen hR d,?_,?_⟩
    · intro _ n m _ hm
      simpa using (v_nonzero hR).mp hm
    · intro hd'
      refine ⟨(v_nonzero hR).mpr (by omega),?_⟩
      intro n1 n2 h1 h2
      omega
  · intro R _ d r hR hd hr
    exact ⟨ell_valid R d r,ell_fingen hR d r hd hr⟩
  · intro R _ d hR hd
    exact ⟨ell_valid R d 0,ell_not_fingen hR d hd⟩
