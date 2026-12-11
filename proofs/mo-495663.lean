import OMAStatements.S_mo_495663
open Algebra
theorem clearDen {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] (a b : R) (ha : algebraMap R K a ≠ 0) (x : K) (hx : x ∈ adjoin R ({algebraMap R K b / algebraMap R K a} : Set K)) : ∃ i : ℕ, ∃ c : R, algebraMap R K a ^ i * x = algebraMap R K c := by
 induction hx using Algebra.adjoin_induction with
 | mem y hy =>
   obtain rfl : y = _ := hy
   exact ⟨1,b,by field_simp⟩
 | algebraMap r => exact ⟨0,r,by simp⟩
 | add x y _ _ hx hy =>
   obtain ⟨i,c,hc⟩ := hx
   obtain ⟨j,d,hd⟩ := hy
   exact ⟨i+j,a^j*c+a^i*d,by simp only [map_add,map_mul,map_pow,←hc,←hd,pow_add]; ring⟩
 | mul x y _ _ hx hy =>
   obtain ⟨i,c,hc⟩ := hx
   obtain ⟨j,d,hd⟩ := hy
   exact ⟨i+j,c*d,by simp only [map_mul,←hc,←hd,pow_add]; ring⟩
theorem OMA.solution : type_of% @OMA.S_mo_495663.main := by
 intro R K _ _ _ _ _ _ a b ha hb hab n q
 have inj := IsFractionRing.injective R K
 have ha' := (map_ne_zero_iff _ inj).2 ha
 have hb' := (map_ne_zero_iff _ inj).2 hb
 constructor
 · rintro ⟨h,k⟩
   obtain ⟨i,c,hc⟩ := clearDen a b ha' _ h
   obtain ⟨j,d,hd⟩ := clearDen b a hb' _ k
   rw [←mul_assoc,←pow_add] at hc hd
   have eq : b^(j+n)*c = a^(i+n)*d := by
     apply inj
     simp only [map_mul,map_pow,←hc,←hd]; ring
   obtain ⟨e,he⟩ := (hab.pow_left.pow_right : IsRelPrime (a^(i+n)) (b^(j+n))).dvd_of_dvd_mul_left ⟨d,eq⟩
   refine ⟨e,?_⟩
   rw [he,map_mul,map_pow] at hc
   exact (mul_left_cancel₀ (pow_ne_zero _ ha') hc).symm
 · rintro ⟨e,rfl⟩
   constructor <;> rw [←map_pow,←map_mul] <;> apply Subalgebra.algebraMap_mem
