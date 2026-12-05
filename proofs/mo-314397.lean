import OMAStatements.S_mo_314397

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace OMA.S_mo_314397

def boxPoint {m N : ℕ} (c : Vec m ℤ) (x : Vec m (Fin N)) : Vec m ℤ :=
  fun i => c i + (x i).val

def count {m : ℕ} (A : Set (Vec m ℤ)) (c : Vec m ℤ) (N : ℕ) : ℕ :=
  Nat.card {x : Vec m (Fin N) // boxPoint c x ∈ A}

def cylinder {m q : ℕ} (S : Set (Vec m (ZMod q))) : Set (Vec m ℤ) :=
  {x | (fun i => (x i : ZMod q)) ∈ S}

def residueEquiv (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i := (i.val : ZMod q)
  invFun a := ⟨a.val,a.val_lt⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])
  right_inv := ZMod.natCast_zmod_val

def blockEquiv {m : ℕ} (k q : ℕ) [NeZero q] (c : Vec m ℤ) :
    Vec m (Fin (k*q)) ≃ Vec m (Fin k) × Vec m (ZMod q) :=
  (Equiv.piCongrRight (fun i : Fin m => finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl _) ((residueEquiv q).trans (Equiv.addLeft (c i : ZMod q)))))).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

theorem block_residue {m : ℕ} (k q : ℕ) [NeZero q] (c : Vec m ℤ)
    (x : Vec m (Fin (k*q))) : (blockEquiv k q c x).2 = fun i => ((boxPoint c x i : ℤ):ZMod q) := by
  funext i
  change (c i : ZMod q) + (((x i).val % q : ℕ):ZMod q) = _
  simp [boxPoint,ZMod.natCast_mod]

theorem block_count {m : ℕ} (k q : ℕ) [NeZero q] (S : Set (Vec m (ZMod q))) (c : Vec m ℤ) :
    count (cylinder S) c (k*q) = k^m * Nat.card S := by
  let e := blockEquiv k q c
  let E : {x : Vec m (Fin (k*q)) // boxPoint c x ∈ cylinder S} ≃ Vec m (Fin k) × S :=
    { toFun := fun x => ((e x.val).1,⟨(e x.val).2,by rw [block_residue]; exact x.property⟩)
      invFun := fun y => ⟨e.symm (y.1,y.2.val),by
        change (fun i => ((boxPoint c _ i : ℤ):ZMod q)) ∈ S
        rw [← block_residue]; change (e (e.symm _)).2 ∈ S
        rw [e.apply_symm_apply]; exact y.2.property⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => by apply Prod.ext <;> simp }
  rw [count,Nat.card_congr E,Nat.card_prod]
  simp [Vec]

theorem count_mono {m : ℕ} {A B : Set (Vec m ℤ)} (h : A ⊆ B) (c : Vec m ℤ) {L N : ℕ} (hs : L≤N) :
    count A c L ≤ count B c N := by
  let f : {x : Vec m (Fin L) // boxPoint c x ∈ A} → {x : Vec m (Fin N) // boxPoint c x ∈ B} :=
    fun x => ⟨fun i => (x.val i).castLE hs,h x.property⟩
  apply Nat.card_le_card_of_injective f
  intro x y he
  apply Subtype.ext; funext i
  apply Fin.ext
  exact congrArg (fun v : {x : Vec m (Fin N) // boxPoint c x ∈ B} => (v.val i).val) he

def frequency {m : ℕ} (A : Set (Vec m ℤ)) (c : Vec m ℤ) (N : ℕ) : ℝ :=
  count A c N / (N:ℝ)^m

theorem div_ratio (q : ℕ) [NeZero q] :
    Tendsto (fun N : ℕ => ((N/q:ℕ):ℝ)/(N:ℝ)) atTop (𝓝 (1/(q:ℝ))) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have harg : Tendsto (fun N : ℕ => (N:ℝ)/(q:ℝ)) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hq).mpr tendsto_natCast_atTop_atTop
  have h := (tendsto_nat_floor_div_atTop.comp harg).div_const (q:ℝ)
  apply h.congr
  intro N
  dsimp only [Function.comp_apply]
  rw [Nat.floor_div_eq_div]
  field_simp

theorem cylinder_density {m : ℕ} (q : ℕ) [NeZero q] (S : Set (Vec m (ZMod q))) (c : ℕ → Vec m ℤ) :
    Tendsto (fun N => frequency (cylinder S) (c N) N) atTop (𝓝 (proportion S)) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hb := div_ratio q
  have hu : Tendsto (fun N : ℕ => (((N/q:ℕ):ℝ)+1)/(N:ℝ)) atTop (𝓝 (1/(q:ℝ))) := by
    simpa only [add_zero,add_div] using hb.add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have H (a : ℕ → ℕ) (ha : Tendsto (fun N => (a N:ℝ)/(N:ℝ)) atTop (𝓝 (1/(q:ℝ)))) :
      Tendsto (fun N => (count (cylinder S) (c N) (a N*q):ℝ)/(N:ℝ)^m)
        atTop (𝓝 (proportion S)) := by
    have h := (ha.pow m).mul_const (Nat.card S:ℝ)
    simpa only [block_count,Nat.cast_mul,Nat.cast_pow,div_pow,one_pow,proportion,
      div_mul_eq_mul_div,one_mul] using h
  apply (H _ hb).squeeze (H (fun N => N/q+1) (by simpa using hu))
  · intro N; apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (count_mono (Subset.rfl : cylinder S ⊆ _) (c N) (Nat.div_mul_le_self N q))
  · intro N; apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (count_mono (Subset.rfl : cylinder S ⊆ _) (c N) (by simpa only [mul_comm q] using (Nat.lt_mul_div_succ N hq).le))

theorem sandwich {m : ℕ} (A : Set (Vec m ℤ)) (d : ℝ)
    (h : ∀ ε : ℝ, 0<ε → ∃ (q : ℕ) (_hq : NeZero q) (U V : Set (Vec m (ZMod q))),
      cylinder U ⊆ A ∧ A ⊆ cylinder V ∧ d-ε < proportion U ∧ proportion V < d+ε)
    (c : ℕ → Vec m ℤ) :
    Tendsto (fun N => frequency A (c N) N) atTop (𝓝 d) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q,hq,U,V,hU,_,hu,-⟩ := h (d-a) (by linarith)
    have hu' : a < proportion U := by linarith
    filter_upwards [(cylinder_density q U c).eventually (lt_mem_nhds hu')] with N hN
    apply hN.trans_le
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (count_mono hU (c N) (le_refl N))
  · intro b hb
    obtain ⟨q,hq,U,V,_,hV,-,hv⟩ := h (b-d) (by linarith)
    have hv' : proportion V < b := by linarith
    filter_upwards [(cylinder_density q V c).eventually (gt_mem_nhds hv')] with N hN
    refine lt_of_le_of_lt ?_ hN
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (count_mono hV (c N) (le_refl N))

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]

theorem fiber_mass {H : Type*} [AddCommGroup H] [Fintype H]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (π : G →+ H) (hsur : Function.Surjective π)
    (hmeas : ∀ y, MeasurableSet (π ⁻¹' {y})) (S : Set H) :
    μ.real (π ⁻¹' S) = (Nat.card S:ℝ) / Nat.card H := by
  classical
  have heq (y : H) : μ.real (π ⁻¹' {y}) = μ.real (π ⁻¹' {0}) := by
    obtain ⟨v,hv⟩ := hsur y
    have he : (fun x : G => v+x) ⁻¹' (π ⁻¹' {y}) = π ⁻¹' {0} := by
      ext x
      simp [hv]
    rw [← he]
    simp [measureReal_def,measure_preimage_add]
  have hm (T : Finset H) : μ.real (π ⁻¹' (T:Set H)) = T.card * μ.real (π ⁻¹' {0}) := by
    rw [← sum_measureReal_preimage_singleton T (fun y _ => hmeas y)]
    simp only [heq,Finset.sum_const,nsmul_eq_mul]
  have htotal := hm Finset.univ
  simp only [Finset.coe_univ,Set.preimage_univ,probReal_univ,Finset.card_univ] at htotal
  have hcard : (Fintype.card H:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  conv_lhs => rw [← S.toFinite.coe_toFinset,hm]
  simp only [Set.Finite.card_toFinset,Nat.card_eq_fintype_card]
  field_simp
  nlinarith [congrArg (fun a : ℝ => a * (Fintype.card S:ℝ)) htotal]

theorem window_density {m : ℕ} (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (ι : Vec m ℤ → G) (W : Set G) (hw : approximable μ ι W) (c : ℕ → Vec m ℤ) :
    Tendsto (fun N => frequency (ι ⁻¹' W) (c N) N) atTop (𝓝 (μ.real W)) := by
  apply sandwich
  intro ε he
  obtain ⟨q,hq,π,U,V,hm,hπ,hU,hV,hgap⟩ := hw ε he
  have hsur : Function.Surjective π := by
    intro y
    refine ⟨ι (fun i => ((y i).val:ℤ)),?_⟩
    rw [hπ]; ext i; simp [ZMod.natCast_zmod_val]
  have mass (S : Set (Vec m (ZMod q))) : μ.real (π ⁻¹' S) = proportion S := by
    rw [fiber_mass μ π hsur hm S,proportion]
    simp [Vec,Nat.card_eq_fintype_card,ZMod.card]
  have aa := measureReal_mono (μ := μ) hU
  have bb := measureReal_mono (μ := μ) hV
  rw [mass,mass] at hgap
  rw [mass] at aa; rw [mass] at bb
  refine ⟨q,hq,U,V,?_,?_,by linarith,by linarith⟩
  · intro x hx; apply hU; change π (ι x) ∈ U; rwa [hπ]
  · intro x hx; have ht := hV hx; change π (ι x) ∈ V at ht; rwa [hπ] at ht

def side (B : ℝ) : ℕ := 2*⌊B⌋₊+1

def corner (m N : ℕ) : Vec m ℤ := fun _ => -((N/2:ℕ):ℤ)

theorem box_bound (k : ℤ) {B : ℝ} (hB : 0≤B) : -B ≤ (k:ℝ) ∧ (k:ℝ) ≤ B ↔
    -(⌊B⌋₊:ℤ) ≤ k ∧ k ≤ (⌊B⌋₊:ℤ) := by
  rw [Int.natCast_floor_eq_floor hB]
  have he : -B ≤ (k:ℝ) ↔ ((-k:ℤ):ℝ) ≤ B := by push_cast; constructor <;> intro h <;> linarith
  rw [he,← Int.le_floor,← Int.le_floor]
  omega

theorem count_points {m : ℕ} {G : Type*} (ι : Vec m ℤ → G) (W : Set G) {B : ℝ} (hB : 0≤B) :
    Nat.card (points ι W B) = count (ι ⁻¹' W) (corner m (side B)) (side B) := by
  let t := ⌊B⌋₊
  have hc (i : Fin m) : corner m (side B) i = -(t:ℤ) := by
    change -(((2*t+1)/2:ℕ):ℤ) = _
    rw [show (2*t+1)/2=t by omega]
  have spec (x : Vec m ℤ) : x ∈ points ι W B ↔
      (∀ i, -(t:ℤ) ≤ x i ∧ x i ≤ (t:ℤ)) ∧ ι x ∈ W := by
    change ((_ ≤ (fun i => (x i:ℝ))) ∧ (fun i => (x i:ℝ)) ≤ _) ∧ _ ↔ _
    change ((∀ i, -B ≤ (x i:ℝ)) ∧ (∀ i, (x i:ℝ) ≤ B)) ∧ _ ↔ _
    simp only [← forall_and,box_bound _ hB,t]
  let E : {x : Vec m (Fin (side B)) // boxPoint (corner m (side B)) x ∈ ι ⁻¹' W} ≃ points ι W B :=
    { toFun := fun x => ⟨boxPoint (corner m (side B)) x.val,(spec _).mpr ⟨fun i => by
        have hi := (x.val i).isLt
        change (x.val i).val < 2*t+1 at hi
        simp only [boxPoint,hc]; omega,x.property⟩⟩
      invFun := fun y => ⟨fun i => ⟨((y.val i)+(t:ℤ)).toNat,by
        have hi := ((spec _).mp y.property).1 i; change _ < 2*t+1; omega⟩,by
        have h : boxPoint (corner m (side B)) (fun i => (⟨((y.val i)+(t:ℤ)).toNat,by
          have hi := ((spec _).mp y.property).1 i; change _ < 2*t+1; omega⟩ : Fin (side B))) = y.val := by
          funext i; have hi := ((spec _).mp y.property).1 i; simp only [boxPoint,hc]; omega
        rw [h]; exact ((spec _).mp y.property).2⟩
      left_inv := fun x => by apply Subtype.ext; funext i; apply Fin.ext; simp [boxPoint,hc]
      right_inv := fun y => by
        apply Subtype.ext; funext i; have hi := ((spec _).mp y.property).1 i
        simp only [boxPoint,hc]; omega }
  exact (Nat.card_congr E).symm

theorem cube_volume {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    {m : ℕ} (W : Set G) {B : ℝ} (hB : 0≤B) :
    ((volume : Measure (Vec m ℝ)).prod μ).real (cube m B ×ˢ W) = (2*B)^m * μ.real W := by
  rw [measureReal_prod_prod]
  congr 1
  change (volume (Icc (fun _ : Fin m => -B) (fun _ => B))).toReal = _
  rw [Real.volume_Icc_pi_toReal (by intro i; dsimp; linarith)]
  simp [two_mul]

theorem side_infinite : Tendsto side atTop atTop := by
  exact tendsto_atTop_mono (fun B => (show ⌊B⌋₊ ≤ side B by unfold side; omega)) tendsto_nat_floor_atTop

theorem relative_side : Tendsto (fun B : ℝ => (side B:ℝ)/(2*B)) atTop (𝓝 1) := by
  have h := (tendsto_nat_floor_div_atTop (R := ℝ)).add
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun B : ℝ => (1/2:ℝ)/B) atTop (𝓝 0))
  rw [add_zero] at h
  apply h.congr; intro B
  simp only [side,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem window_volume {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {m : ℕ} (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (ι : Vec m ℤ → G) (W : Set G) (hw : approximable μ ι W) (hp : 0<μ.real W) :
    Tendsto (fun B : ℝ => |(Nat.card (points ι W B):ℝ) -
      ((volume : Measure (Vec m ℝ)).prod μ).real (cube m B ×ˢ W)| /
      ((volume : Measure (Vec m ℝ)).prod μ).real (cube m B ×ˢ W)) atTop (𝓝 0) := by
  have h := ((window_density μ ι W hw (corner m)).comp side_infinite).mul (relative_side.pow m)
  simp only [one_pow,mul_one] at h
  have hratio := h.div_const (μ.real W)
  rw [div_self hp.ne'] at hratio
  have hzero := (hratio.sub_const 1).abs
  rw [sub_self,abs_zero] at hzero
  apply hzero.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  change |frequency _ _ _ * ((side B:ℝ)/(2*B))^m / μ.real W - 1| = _
  rw [count_points ι W hB.le,cube_volume μ W hB.le,frequency,div_pow]
  have hside : (0:ℝ) < side B := by exact_mod_cast (show 0 < side B by unfold side; omega)
  have hvolume : 0 < (2*B)^m * μ.real W := by positivity
  rw [← abs_of_pos hvolume,← abs_div]
  congr 1
  field_simp
  rw [abs_of_pos hvolume]

local instance (p : Nat.Primes) : Fact p.1.Prime := primeFact p
local instance (p : ℕ) [Fact p.Prime] : MeasurableSpace ℤ_[p] := padicMeas p
local instance (p : ℕ) [Fact p.Prime] : BorelSpace ℤ_[p] := padicBorel p

theorem reduction_fiber {m : ℕ} (p : Nat.Primes) (k : ℕ) (y : Vec m (ZMod (p.val^k))) :
    MeasurableSet ((reduction m p k) ⁻¹' {y}) := by
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  let a : Fin m → ℤ_[p.val] := fun i => ((y i).val:ℤ_[p.val])
  have ha (i : Fin m) : PadicInt.toZModPow k (a i) = y i := by simp [a]
  have eq : (reduction m p k) ⁻¹' {y} =
      ⋂ i : Fin m, {x : IntegralPart m | ‖x p i-a i‖ ≤ (p.val:ℝ)^(-k:ℤ)} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_iInter,mem_ofPred_eq,funext_iff]
    apply forall_congr'; intro i
    change PadicInt.toZModPow k (x p i) = y i ↔ _
    rw [PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,ha,sub_eq_zero]
  rw [eq]; apply MeasurableSet.iInter; intro i
  apply measurableSet_le _ measurable_const
  have hp : Measurable (fun x : IntegralPart m => x p) := measurable_pi_apply p
  have hi : Measurable (fun x : Vec m ℤ_[p.val] => x i) := measurable_pi_apply i
  exact ((hi.comp hp).sub_const (a i)).norm

theorem reduction_diagonal {m : ℕ} (p : Nat.Primes) (k : ℕ) (x : Vec m ℤ) :
    reduction m p k (diagonal x) = fun i => (x i : ZMod (p.val^k)) := by
  ext i; change PadicInt.toZModPow k ((x i):ℤ_[p.val]) = _; simp

theorem one_cylinder {m : ℕ} (μ : Measure (IntegralPart m)) (p : Nat.Primes)
    (k : ℕ) (S : Set (Vec m (ZMod (p.val^k)))) :
    approximable μ diagonal ((reduction m p k) ⁻¹' S) := by
  intro ε he
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  exact ⟨p.val^k,inferInstance,reduction m p k,S,S,reduction_fiber p k,
    reduction_diagonal p k,Subset.rfl,Subset.rfl,by simpa using he⟩

theorem full (m : ℕ) (μ : Measure (IntegralPart m)) [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant] :
    (∀ (W : Set (IntegralPart m)), approximable μ diagonal W → 0<μ.real W →
      Tendsto (fun B : ℝ => |(Nat.card (points diagonal W B):ℝ) -
        ((volume : Measure (Vec m ℝ)).prod μ).real (cube m B ×ˢ W)| /
        ((volume : Measure (Vec m ℝ)).prod μ).real (cube m B ×ˢ W)) atTop (𝓝 0)) ∧
    (∀ (p : Nat.Primes) (k : ℕ) (S : Set (Vec m (ZMod (p.val^k)))),
      approximable μ diagonal ((reduction m p k) ⁻¹' S) ∧
        μ.real ((reduction m p k) ⁻¹' S) = proportion S) := by
  refine ⟨fun W hw hp => window_volume μ diagonal W hw hp,?_⟩
  intro p k S
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  refine ⟨one_cylinder μ p k S,?_⟩
  have hsur : Function.Surjective (reduction m p k) := by
    intro y; refine ⟨diagonal (fun i => ((y i).val:ℤ)),?_⟩
    rw [reduction_diagonal]; ext i; simp
  rw [fiber_mass μ _ hsur (reduction_fiber p k) S,proportion]
  simp [Vec,Nat.card_eq_fintype_card,ZMod.card]

end OMA.S_mo_314397

theorem OMA.solution : type_of% @OMA.S_mo_314397.main := by
  exact OMA.S_mo_314397.full
