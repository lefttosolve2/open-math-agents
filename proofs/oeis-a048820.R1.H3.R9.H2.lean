import OMAReductions.R_oeis_a048820_R1_H3_R9
namespace MinkowskiLocalSlopes.Mesh.Blocks
def digits : ℕ→ℕ→List ℕ
  | 0,_=>[]
  | m+1,j=>(j%64)::digits m (j/64)

end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Finset

/-- Integer weight for a fixed six-bit word. Summing over all last words gives 2047. -/
def wordMass (i m j : ℕ) := ((digits m j).map fun d=>if d=i then 31 else 32).prod

private theorem stride (g : ℕ→ℕ) (s b : ℕ) :
    ∑ i∈range (s*b),g i = ∑ j∈range s,∑ k∈range b,g (j*b+k) := by
  induction s with
  | zero=>simp
  | succ s ih=>rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

private theorem mass_total {i : ℕ} (word : i<64) (m : ℕ) :
    ∑ j∈range (64^m),wordMass i m j=2047^m := by
  induction m with
  | zero=>simp [wordMass,digits]
  | succ m ih=>
    rw [pow_succ,stride]
    have flat (j : ℕ) : (∑ k∈range 64,wordMass i (m+1) (j*64+k))=2047*wordMass i m j := by
      have each (k : ℕ) (hk : k∈range 64) : wordMass i (m+1) (j*64+k)=(if k=i then 31 else 32)*wordMass i m j := by
        have less:=mem_range.mp hk
        simp [wordMass,digits,Nat.add_mod,Nat.mod_eq_of_lt less,show (j*64+k)/64=j by omega]
      rw [sum_congr rfl each,←Finset.sum_mul]
      have table : ∀ z : Fin 64, (∑ k∈range 64,if k=z.val then 31 else 32)=2047 := by decide +kernel
      rw [table ⟨i,word⟩]
    simp_rw [flat]
    rw [←Finset.mul_sum,ih,pow_succ,Nat.mul_comm]

theorem mass_formula (i m j : ℕ) :
    let c:=(digits m j).count i
    wordMass i m j=31^c*32^(m-c) ∧ c ≤ m := by
  induction m generalizing j with
  | zero=>simp [wordMass,digits]
  | succ m ih=>
    obtain ⟨before,fit⟩:=ih (j/64)
    have one : wordMass i (m+1) j=(if j%64=i then 31 else 32)*wordMass i m (j/64) := rfl
    let c:=(digits m (j/64)).count i
    change wordMass i m (j/64)=31^c*32^(m-c) at before
    change c ≤ m at fit
    by_cases same : j%64=i
    · have cnt : (digits (m+1) j).count i=c+1 := by simp [digits,List.count_cons,same,c]
      dsimp only
      rw [cnt,one,if_pos same,before,Nat.add_sub_add_right,pow_succ]
      exact ⟨by ring,by omega⟩
    · have cnt : (digits (m+1) j).count i=c := by simp [digits,List.count_cons,same,c]
      dsimp only
      rw [cnt,one,if_neg same,before,show m+1-c=m-c+1 by omega,pow_succ]
      exact ⟨by ring,by omega⟩
end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Finset

theorem rare_card {i m B : ℕ} (word : i < 64) (depth : B ≤ m) :
    ((range (64^m)).filter (fun j=>(digits m j).count i ≤ B)).card*(31^B*32^(m-B)) ≤ 2047^m := by
  let E:=(range (64^m)).filter (fun j=>(digits m j).count i ≤ B)
  have cell (j : ℕ) (mem : j∈E) : 31^B*32^(m-B) ≤ wordMass i m j := by
    let c:=(digits m j).count i
    have le : c ≤ B := (mem_filter.mp mem).2
    have dm : m-c=(B-c)+(m-B) := by omega
    have mass:=(mass_formula i m j).1
    change wordMass i m j=31^c*32^(m-c) at mass
    rw [mass,dm,pow_add]
    have eq : 31^B=31^c*31^(B-c) := by rw [←pow_add];congr 1;omega
    rw [eq,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_left (by decide : 31 ≤ 32) _
  change E.card*_≤_
  calc
    _ = ∑ _j∈E,31^B*32^(m-B) := by simp
    _ ≤ ∑ j∈E,wordMass i m j := sum_le_sum cell
    _ ≤ ∑ j∈range (64^m),wordMass i m j := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)
    _ = _ := MinkowskiLocalSlopes.Mesh.Blocks.mass_total word _

theorem strict_saving : 2047^66 < 64^66*(31*32^65) := by decide +kernel

theorem sixty_six_blocks {i : ℕ} (word : i < 64) (B : ℕ) :
    ((range (64^(66*B))).filter (fun j=>(digits (66*B) j).count i ≤ B)).card*(31*32^65)^B ≤ (2047^66)^B := by
  have h:=rare_card (m:=66*B) (B:=B) word (by omega)
  rw [show 66*B-B=65*B by omega, pow_mul (32:ℕ), ←mul_pow, pow_mul (2047:ℕ)] at h
  exact h
end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh.Blocks
def rarePrefixes (i B : ℕ) := (Finset.range (64^(66*B))).filter fun j=>(digits (66*B) j).count i ≤ B

theorem rare_prefix_card (i : Fin 64) (B : ℕ) :
    (rarePrefixes i B).card*(31*32^65)^B≤(2047^66)^B := sixty_six_blocks i.isLt B
end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Filter Finset MeasureTheory OMA.S_oeis_a048820
open scoped ENNReal

noncomputable def rareRatio : ℝ := 2047^66 / (64^66 * (31*32^65))
theorem ratio_pos : 0<rareRatio := by unfold rareRatio;positivity
theorem ratio_lt : rareRatio<1 := by
  unfold rareRatio
  apply (div_lt_one (by positivity)).mpr
  exact_mod_cast strict_saving

def wordCover (i : Fin 64) (B : ℕ) : Set ℝ :=
  ⋃ j∈rarePrefixes i B,Ico ((j:ℝ)/2^(396*B)) ((j+1:ℝ)/2^(396*B))

set_option maxRecDepth 12000 in
private theorem normalized_card (i : Fin 64) (B : ℕ) :
    ((rarePrefixes i B).card:ℝ)/2^(396*B)≤rareRatio^B := by
  have h : ((rarePrefixes i B).card:ℝ)*(31*32^65)^B≤(2047^66)^B := by exact_mod_cast rare_prefix_card i B
  have eq : (2:ℝ)^(396*B)=(64^66)^B := by rw [show 396*B=6*(66*B) by omega,pow_mul (2:ℝ) 6 (66*B),show (2:ℝ)^6=64 by norm_num,pow_mul]
  rw [eq,rareRatio,div_pow,mul_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  convert mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ)≤(64^66)^B) using 1 <;> ring

theorem cover_measure (i : Fin 64) (B : ℕ) : volume (wordCover i B) ≤ (ENNReal.ofReal rareRatio)^B := by
  have width (j : ℕ) : volume (Ico ((j:ℝ)/2^(396*B)) ((j+1:ℝ)/2^(396*B)))=ENNReal.ofReal (1/2^(396*B)) := by
    rw [Real.volume_Ico]
    congr 1
    ring
  calc
    _ ≤ ∑ j∈rarePrefixes i B,volume (Ico ((j:ℝ)/2^(396*B)) ((j+1:ℝ)/2^(396*B))) := measure_biUnion_finset_le _ _
    _ = ((rarePrefixes i B).card:ℝ≥0∞)*ENNReal.ofReal (1/2^(396*B)) := by simp [width]
    _ = ENNReal.ofReal (((rarePrefixes i B).card:ℝ)/2^(396*B)) := by
      simp only [div_eq_mul_inv,one_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (rareRatio^B) := ENNReal.ofReal_le_ofReal (normalized_card i B)
    _ = _ := ENNReal.ofReal_pow ratio_pos.le _

def exceptional : Set ℝ := ⋃ i : Fin 64,limsup (wordCover i) atTop

theorem exceptional_null : volume exceptional=0 := by
  apply measure_iUnion_null
  intro i
  apply measure_limsup_atTop_eq_zero
  apply ne_of_lt
  calc
    ∑' b : ℕ, volume (wordCover i b) ≤ ∑' b : ℕ, (ENNReal.ofReal rareRatio)^b := ENNReal.tsum_le_tsum (cover_measure i)
    _ < ⊤ := by
      rw [ENNReal.tsum_geometric,ENNReal.inv_lt_top]
      exact tsub_pos_of_lt (by simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr ratio_lt)

end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh.Blocks
private theorem export_digits (m j : ℕ) :
    Nat.rec (motive:=fun _=>ℕ→List ℕ) (fun _=>[]) (fun _ rec j=>j%64::rec (j/64)) m j=digits m j := by
  induction m generalizing j with
  | zero=>rfl
  | succ m ih=>simp [digits,ih]
theorem nullSize : OMA.R_oeis_a048820_R1_H3_R9.H2 := by
  unfold OMA.R_oeis_a048820_R1_H3_R9.H2
  dsimp only
  simp only [export_digits]
  exact ⟨exceptional_null,rare_prefix_card⟩
end MinkowskiLocalSlopes.Mesh.Blocks
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R9.H2 := MinkowskiLocalSlopes.Mesh.Blocks.nullSize
