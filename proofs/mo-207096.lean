import OMAStatements.S_mo_207096

namespace D8Newton
open OMA.S_mo_207096
open scoped Pointwise

abbrev Exp (n : ℕ) := Fin n → ℕ
abbrev Vec (n : ℕ) := Fin n → ℚ

def castVec {n : ℕ} (a : Exp n) : Vec n := fun j => (a j : ℚ)
def orthant (n : ℕ) : Set (Vec n) := {v | ∀ j, 0 ≤ v j}

lemma np_convex {n : ℕ} (A : Finset (Exp n)) : Convex ℚ (NP A) := by
  intro v hv w hw a b ha hb hab
  rcases hv with ⟨hv,c,hc,hc1,hcv⟩
  rcases hw with ⟨hw,d,hd,hd1,hdw⟩
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hv j)) (mul_nonneg hb (hw j)),
    fun x => a*c x+b*d x,?_,?_,?_⟩
  · intro x hx
    exact add_nonneg (mul_nonneg ha (hc x hx)) (mul_nonneg hb (hd x hx))
  · rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hc1,hd1]
    simpa only [mul_one] using hab
  · intro j
    calc
      (∑ x ∈ A,(a*c x+b*d x)*(x j : ℚ)) =
          a*(∑ x ∈ A,c x*(x j : ℚ))+b*(∑ x ∈ A,d x*(x j : ℚ)) := by
            simp only [add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ a*v j+b*w j := add_le_add (mul_le_mul_of_nonneg_left (hcv j) ha)
        (mul_le_mul_of_nonneg_left (hdw j) hb)

lemma generator_mem {n : ℕ} {A : Finset (Exp n)} {a : Exp n} (ha : a ∈ A) :
    castVec a ∈ NP A := by
  classical
  refine ⟨fun j => Nat.cast_nonneg _,fun x => if x=a then 1 else 0,?_,?_,?_⟩
  · intro x hx
    dsimp only
    split_ifs <;> norm_num
  · simp [ha]
  · intro j
    simp [castVec,ha]

lemma np_add_nonneg {n : ℕ} {A : Finset (Exp n)} {u v : Vec n}
    (hu : u ∈ NP A) (hv : v ∈ orthant n) : u+v ∈ NP A := by
  rcases hu with ⟨hu,c,hc,hc1,hcu⟩
  refine ⟨fun j => add_nonneg (hu j) (hv j),c,hc,hc1,?_⟩
  intro j
  exact (hcu j).trans (le_add_of_nonneg_right (hv j))

lemma np_hull {n : ℕ} (A : Finset (Exp n)) :
    NP A = convexHull ℚ (castVec '' (A : Set (Exp n)))+orthant n := by
  classical
  ext v
  constructor
  · rintro ⟨hv,c,hc,hc1,hcv⟩
    let u : Vec n := ∑ a ∈ A,c a • castVec a
    have hu : u ∈ convexHull ℚ (castVec '' (A : Set (Exp n))) := by
      have h := A.centerMass_mem_convexHull hc (by rw [hc1];norm_num)
        (fun a ha => (show castVec a ∈ castVec '' (A : Set (Exp n)) from ⟨a,ha,rfl⟩))
      simpa only [Finset.centerMass_eq_of_sum_1 _ _ hc1] using h
    refine ⟨u,hu,v-u,?_,?_⟩
    · intro j
      apply sub_nonneg.mpr
      simpa only [u,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,castVec] using hcv j
    · abel
  · rintro ⟨u,hu,w,hw,rfl⟩
    apply np_add_nonneg _ hw
    apply convexHull_min _ (np_convex A) hu
    rintro x ⟨a,ha,rfl⟩
    exact generator_mem ha

end D8Newton

namespace D8Newton
open OMA.S_mo_207096
open scoped Pointwise

lemma castVec_add {n : ℕ} (a b : Exp n) : castVec (a+b)=castVec a+castVec b := by
  ext j
  simp [castVec]

lemma cast_image_add {n : ℕ} (A B : Finset (Exp n)) :
    castVec '' ((A+B : Finset (Exp n)) : Set (Exp n)) =
      castVec '' (A : Set (Exp n)) + castVec '' (B : Set (Exp n)) := by
  classical
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    rcases Finset.mem_add.mp hw with ⟨a,ha,b,hb,rfl⟩
    exact ⟨castVec a,⟨a,ha,rfl⟩,castVec b,⟨b,hb,rfl⟩,(castVec_add a b).symm⟩
  · rintro ⟨u,⟨a,ha,rfl⟩,w,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨a+b,Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩,castVec_add a b⟩

lemma orthant_add (n : ℕ) : orthant n+orthant n=orthant n := by
  ext v
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact fun j => add_nonneg (ha j) (hb j)
  · intro hv
    exact ⟨v,hv,0,fun j => le_rfl,add_zero v⟩

lemma np_add {n : ℕ} (A B : Finset (Exp n)) : NP (A+B)=NP A+NP B := by
  rw [np_hull (A+B),cast_image_add,convexHull_add,np_hull A,np_hull B]
  symm
  calc
    (convexHull ℚ (castVec '' (A : Set (Exp n)))+orthant n)+
        (convexHull ℚ (castVec '' (B : Set (Exp n)))+orthant n) =
      (convexHull ℚ (castVec '' (A : Set (Exp n)))+
        convexHull ℚ (castVec '' (B : Set (Exp n))))+(orthant n+orthant n) :=
          add_add_add_comm _ _ _ _
    _ = _ := by rw [orthant_add]

lemma np_double {n : ℕ} (A : Finset (Exp n)) : NP (A+A)=(2 : ℚ) • NP A := by
  rw [np_add]
  have h := (np_convex A).add_smul (p := (1 : ℚ)) (q := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h.symm

lemma np_triple {n : ℕ} (A : Finset (Exp n)) : NP (A+A+A)=(3 : ℚ) • NP A := by
  rw [np_add,np_double]
  have h := (np_convex A).add_smul (p := (2 : ℚ)) (q := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h.symm

lemma whole (n : ℕ) (A B : Finset (Fin n → ℕ)) :
    NP (A+A+(B+B+B))={v | ∃ x ∈ NP A,∃ y ∈ NP B,v=(2 : ℚ) • x+(3 : ℚ) • y} := by
  rw [np_add,np_double,np_triple]
  ext v
  constructor
  · rintro ⟨u,⟨x,hx,rfl⟩,w,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x,hx,y,hy,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩

end D8Newton

theorem OMA.solution : type_of% @OMA.S_mo_207096.main := D8Newton.whole
