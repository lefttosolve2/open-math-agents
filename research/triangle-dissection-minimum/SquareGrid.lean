import BorderSquare
import GramRows
import SpectralBound
open Set Matrix
namespace TriLower.PartitionProfile

theorem square_grid_certificate {n : ℕ} (P : PartitionProfile n) :
    ∃ d : ℕ, 0<d ∧ d≤3^n ∧ ∀ v, ∃ z : ℤ, (d : ℝ)*(P.p v)^2=z := by
  obtain ⟨r,hr,B,bin,sparse,w,C,castB,bal,sp,ind⟩ := P.gram_rows
  let G := B*Bᵀ
  let M := C*Cᵀ
  have mapG : G.map (fun z : ℤ => (z : ℝ))=M := by
    change (B*Bᵀ).map (Int.castRingHom ℝ)=C*Cᵀ
    rw [Matrix.map_mul]
    have h : B.map (Int.castRingHom ℝ)=C := castB
    have ht : Bᵀ.map (Int.castRingHom ℝ)=Cᵀ := congrArg Matrix.transpose h
    rw [h,ht]
  have gd : (G.det : ℝ)=M.det := (Int.cast_det G).trans (congrArg Matrix.det mapG)
  have pos := sparse_gram_det_bound hr B bin sparse
  have ker : LinearMap.ker M.mulVecLin=⊥ := by
    have e := Matrix.ker_mulVecLin_transpose_mul_self Cᵀ
    rw [Matrix.transpose_transpose] at e
    rw [show M=C*Cᵀ from rfl,e,LinearMap.ker_eq_bot]
    exact Matrix.mulVec_injective_iff.mpr (by simpa using ind)
  have nz : M.det≠0 := ((M.isUnit_iff_isUnit_det).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp ker))).ne_zero
  have ip : 0<G.det := lt_of_le_of_ne pos.1 fun h => nz (gd ▸ by simp [←h])
  rw [←Matrix.col_transpose,←Matrix.range_mulVecLin] at sp
  obtain ⟨x,hx⟩ := sp
  change Cᵀ *ᵥ x=P.p at hx
  have mx : M *ᵥ x=fun i=>(w i : ℝ) := by rw [←bal,←hx,Matrix.mulVec_mulVec]
  have area : P.p ⬝ᵥ P.p=1 := by simpa [dotProduct,pow_two] using P.area
  have unit : (fun i=>(w i : ℝ)) ⬝ᵥ x=1 := by
    rw [←bal,dotProduct_comm,←C.dotProduct_transpose_mulVec,hx,area]
  let d := G.det.toNat
  have cd : (d:ℤ)=G.det := Int.toNat_of_nonneg ip.le
  refine ⟨d,?_,?_,?_⟩
  · have h : (0:ℤ)<(d:ℤ) := cd ▸ ip
    exact_mod_cast h
  · have h : (d:ℤ)≤(3:ℤ)^n := cd.trans_le pos.2
    exact_mod_cast h
  · intro i
    obtain ⟨z,hz⟩ := border_square G w (B.col i) M mapG (by simp [M,Matrix.transpose_mul]) nz x mx unit
    have eq : (fun j => (B.col i j : ℝ)) ⬝ᵥ x=P.p i := by
      rw [←hx,←castB]; rfl
    have castd : (d:ℝ)=G.det := by exact_mod_cast cd
    exact ⟨z,by rwa [eq,←castd] at hz⟩

/-- A single common denominator for the original signed widths has square at most 3^n. -/
theorem small_integer_grid {n : ℕ} (P : PartitionProfile n) :
    ∃ (D : ℕ) (s : Fin n → ℤ), 0<D ∧ D^2≤3^n ∧ ∀ v,(D : ℝ)*P.p v=s v := by
  obtain ⟨d,hd,le,sq⟩ := P.square_grid_certificate
  obtain ⟨q,_,_,_,eq⟩ := P.rational_certificate
  let D := Nat.floorRoot 2 d
  have pos : 0<D := Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide,hd.ne'⟩)
  have dv : D^2 ∣ d := Nat.floorRoot_pow_dvd
  have den (i : Fin n) : (q i).den ∣ D := by
    apply Nat.pow_dvd_iff_dvd_floorRoot.mp
    obtain ⟨z,hz⟩ := sq i
    rw [eq i] at hz
    have rat : (d : ℚ)*(q i)^2=z := by exact_mod_cast hz
    have h : (q i)^2=Rat.divInt z (d:ℤ) := by
      rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by exact_mod_cast hd.ne' : (d:ℚ)≠0)]
      linarith
    have H := Rat.den_dvd z (d:ℤ)
    rw [←h,Rat.den_pow] at H
    exact_mod_cast H
  have ints (i : Fin n) : ∃ z : ℤ, (D : ℝ)*P.p i=z := by
    obtain ⟨m,hm⟩ := den i
    refine ⟨m*(q i).num,?_⟩
    rw [eq i,hm]
    have h := congrArg (fun t : ℚ => (t : ℝ)) (q i).num_div_den
    push_cast at h ⊢
    rw [div_eq_iff (by exact_mod_cast (q i).den_nz : ((q i).den : ℝ)≠0)] at h
    linarith only [congrArg (fun z : ℝ => (m : ℝ)*z) h]
  choose s hs using ints
  exact ⟨D,s,pos,(Nat.le_of_dvd hd dv).trans le,hs⟩

end TriLower.PartitionProfile
