import OMAStatements.S_mo_338408
import Mathlib

-- Problem: mo-338408
-- Upstream: https://mathoverflow.net/questions/338408
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_338408
open S_mo_338408

local instance group {R : CommRingData} (N : RMod R) : AddCommGroup N.Carrier :=
  letI : Add N.Carrier := ⟨N.add⟩
  letI : Zero N.Carrier := ⟨N.zero⟩
  letI : Neg N.Carrier := ⟨N.neg⟩
  { AddGroup.ofLeftAxioms N.add_assoc N.zero_add (fun a => (N.add_comm _ _).trans (N.add_neg a)) with
    add_comm := N.add_comm }

variable {R : CommRingData}

def scalar (N : RMod R) (r : R.Carrier) : N.Carrier →+ N.Carrier where
  toFun := N.smul r
  map_add' := N.smul_add r
  map_zero' := by
    have h : N.smul r 0 = N.smul r 0 + N.smul r 0 := by
      change N.smul r N.zero = N.add (N.smul r N.zero) (N.smul r N.zero)
      simpa only [N.zero_add] using N.smul_add r N.zero N.zero
    exact (add_left_cancel (show N.smul r 0 + 0 = N.smul r 0 + N.smul r 0 by rwa [add_zero])).symm

def lin {M N : RMod R} (f : RLinMap M N) : M.Carrier →+ N.Carrier where
  toFun := f.toFun
  map_add' := f.map_add
  map_zero' := f.map_zero

lemma sum_eq (N : RMod R) (m : ℕ) (f : Fin m → N.Carrier) :
    modSumFin N m f = ∑ i, f i := by
  induction m with
  | zero => simp [modSumFin]; rfl
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    change f (Fin.last m) + modSumFin N m (fun i => f i.castSucc) = _
    rw [ih, add_comm]

def D (P : FreeResData R) (N : RMod R) (n : ℕ) :
    (Fin (P.rank n) → N.Carrier) →+ (Fin (P.rank (n+1)) → N.Carrier) where
  toFun := homDiff P N n
  map_zero' := by
    funext k
    change modSumFin N _ (fun i => scalar N (P.mat n k i) 0) = 0
    rw [sum_eq]
    simp
  map_add' := by
    intro a b
    funext k
    change modSumFin N _ (fun i => scalar N (P.mat n k i) (a i + b i)) =
      modSumFin N _ (fun i => scalar N (P.mat n k i) (a i)) +
      modSumFin N _ (fun i => scalar N (P.mat n k i) (b i))
    simp only [sum_eq, map_add, Finset.sum_add_distrib]

def F (P : FreeResData R) {M N : RMod R} (f : RLinMap M N) (n : ℕ) :
    (Fin (P.rank n) → M.Carrier) →+ (Fin (P.rank n) → N.Carrier) where
  toFun a i := f.toFun (a i)
  map_zero' := funext fun _ => f.map_zero
  map_add' a b := funext fun i => f.map_add (a i) (b i)

lemma commute (P : FreeResData R) {M N : RMod R} (f : RLinMap M N) (n : ℕ)
    (a : Fin (P.rank n) → M.Carrier) :
    D P N n (F P f n a) = F P f (n+1) (D P M n a) := by
  funext k
  change modSumFin N _ (fun i => N.smul (P.mat n k i) (f.toFun (a i))) =
    lin f (modSumFin M _ (fun i => M.smul (P.mat n k i) (a i)))
  simp only [sum_eq, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (f.map_smul _ _).symm

lemma scalar_sum (N : RMod R) (m : ℕ) (a : Fin m → R.Carrier) (v : N.Carrier) :
    N.smul (ringSumFin R m a) v = ∑ i, N.smul (a i) v := by
  induction m with
  | zero =>
    simp only [ringSumFin, Finset.univ_eq_empty, Finset.sum_empty]
    have h : N.smul R.zero v = N.smul R.zero v + N.smul R.zero v := by
      change N.smul R.zero v = N.add (N.smul R.zero v) (N.smul R.zero v)
      simpa only [R.zero_add] using N.add_smul R.zero R.zero v
    exact (add_left_cancel (show N.smul R.zero v + 0 = N.smul R.zero v + N.smul R.zero v by rwa [add_zero])).symm
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    change N.smul (R.add (a (Fin.last m)) (ringSumFin R m (fun i => a i.castSucc))) v = _
    rw [N.add_smul, ih]
    exact add_comm _ _

lemma square (P : FreeResData R) (N : RMod R) (n : ℕ) (a : Fin (P.rank n) → N.Carrier) :
    D P N (n+1) (D P N n a) = 0 := by
  funext k
  change modSumFin N _ (fun j => scalar N (P.mat (n+1) k j)
    (modSumFin N _ (fun i => N.smul (P.mat n j i) (a i)))) = 0
  simp only [sum_eq, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  change (∑ j, N.smul (P.mat (n+1) k j) (N.smul (P.mat n j i) (a i))) = 0
  simp only [← N.mul_smul, ← scalar_sum, P.comp_zero]
  have h : N.smul R.zero (a i) = N.smul R.zero (a i) + N.smul R.zero (a i) := by
    change N.smul R.zero (a i) = N.add (N.smul R.zero (a i)) (N.smul R.zero (a i))
    simpa only [R.zero_add] using N.add_smul R.zero R.zero (a i)
  exact (add_left_cancel (show N.smul R.zero (a i) + 0 = N.smul R.zero (a i) + N.smul R.zero (a i) by rwa [add_zero])).symm


def B (P : FreeResData R) (N : RMod R) :
    (n : ℕ) → AddSubgroup (Fin (P.rank n) → N.Carrier)
  | 0 => ⊥
  | n+1 => (D P N n).range

lemma b_iff (P : FreeResData R) (N : RMod R) (n : ℕ) (a : Fin (P.rank n) → N.Carrier) :
    IsCoboundary P N n a ↔ a ∈ B P N n := by
  cases n <;> rfl

lemma rel_iff (P : FreeResData R) (N : RMod R) (n : ℕ) (a b : Cocycle P N n) :
    CohomRel P N n a b ↔ a.val - b.val ∈ B P N n := b_iff P N n _

def cs (P : FreeResData R) (N : RMod R) (n : ℕ) : Setoid (Cocycle P N n) where
  r := CohomRel P N n
  iseqv := by
    constructor
    · intro a
      rw [rel_iff, sub_self]
      exact (B P N n).zero_mem
    · intro a b hab
      rw [rel_iff] at *
      rw [← neg_sub]
      exact (B P N n).neg_mem hab
    · intro a b c hab hbc
      rw [rel_iff] at *
      rw [← sub_add_sub_cancel a.val b.val c.val]
      exact (B P N n).add_mem hab hbc

lemma qeq (P : FreeResData R) (N : RMod R) (n : ℕ) (a b : Cocycle P N n) :
    Quot.mk (CohomRel P N n) a = Quot.mk _ b ↔ a.val - b.val ∈ B P N n := by
  let _ := cs P N n
  exact ⟨fun h => (rel_iff P N n a b).mp (Quotient.exact h),
    fun h => Quot.sound ((rel_iff P N n a b).mpr h)⟩

def cz (P : FreeResData R) (N : RMod R) (n : ℕ) (a : Fin (P.rank n) → N.Carrier)
    (h : D P N n a = 0) : Cocycle P N n := ⟨a,h⟩

lemma zval (P : FreeResData R) (N : RMod R) (n : ℕ) (z : Cocycle P N n) :
    D P N n z.val = 0 := z.property

lemma qzero (P : FreeResData R) (N : RMod R) (n : ℕ) (a : Cocycle P N n) :
    Quot.mk (CohomRel P N n) a = extZero P N n ↔ a.val ∈ B P N n := by
  change Quot.mk _ a = Quot.mk _ (cz P N n 0 (map_zero _)) ↔ _
  rw [qeq]
  change a.val - 0 ∈ _ ↔ _
  rw [sub_zero]

lemma qmap (P : FreeResData R) {M N : RMod R} (f : RLinMap M N) (n : ℕ) (a : Cocycle P M n) :
    extMap P f n (Quot.mk _ a) = Quot.mk _ (mapCocycle P f n a) := rfl

lemma qmapzero (P : FreeResData R) {M N : RMod R} (f : RLinMap M N) (n : ℕ) (a : Cocycle P M n) :
    extMap P f n (Quot.mk _ a) = extZero P N n ↔ F P f n a.val ∈ B P N n := by
  rw [qmap, qzero]
  rfl

lemma qmap_eq (P : FreeResData R) {M N : RMod R} (f : RLinMap M N) (n : ℕ)
    (a : Cocycle P M n) (b : Cocycle P N n) :
    extMap P f n (Quot.mk _ a) = Quot.mk _ b ↔ F P f n a.val - b.val ∈ B P N n := by
  rw [qmap, qeq]
  rfl

lemma map_B (P : FreeResData R) {M N : RMod R} (f : RLinMap M N) (n : ℕ)
    (a : Fin (P.rank n) → M.Carrier) (ha : a ∈ B P M n) :
    F P f n a ∈ B P N n := by
  cases n with
  | zero =>
    have h : a = 0 := ha
    rw [h, map_zero]
    exact (B P N 0).zero_mem
  | succ n =>
    obtain ⟨b,hb⟩ := ha
    exact ⟨F P f n b, by rw [commute, hb]⟩

lemma B_cycle (P : FreeResData R) (N : RMod R) (n : ℕ)
    (a : Fin (P.rank n) → N.Carrier) (ha : a ∈ B P N n) : D P N n a = 0 := by
  cases n with
  | zero =>
    have h : a = 0 := ha
    rw [h, map_zero]
  | succ n =>
    obtain ⟨b,rfl⟩ := ha
    exact square P N n b


section Exact
variable (P : FreeResData R) {K E Q : RMod R} (f : RLinMap K E) (g : RLinMap E Q)
variable (hf : Function.Injective f.toFun) (hg : Function.Surjective g.toFun)
variable (hex : ∀ e, g.toFun e = Q.zero ↔ ∃ k, f.toFun k = e)

include hf in
lemma Finj (n : ℕ) : Function.Injective (F P f n) := by
  intro a b h
  funext i
  exact hf (congrFun h i)

include hg in
lemma Fsurj (n : ℕ) : Function.Surjective (F P g n) := by
  intro a
  choose b hb using fun i => hg (a i)
  exact ⟨b, funext hb⟩

include hex in
lemma Fexact (n : ℕ) (e : Fin (P.rank n) → E.Carrier) :
    F P g n e = 0 ↔ ∃ k, F P f n k = e := by
  constructor
  · intro h
    choose k hk using fun i => (hex (e i)).mp (congrFun h i)
    exact ⟨k, funext hk⟩
  · rintro ⟨k,rfl⟩
    exact funext fun i => (hex (f.toFun (k i))).mpr ⟨k i,rfl⟩

include hex in
lemma FGzero (n : ℕ) (a : Fin (P.rank n) → K.Carrier) :
    F P g n (F P f n a) = 0 :=
  (Fexact P f g hex n _).mpr ⟨a,rfl⟩

include hg in
lemma liftB (n : ℕ) (a : Fin (P.rank n) → Q.Carrier) (ha : a ∈ B P Q n) :
    ∃ b ∈ B P E n, F P g n b = a := by
  cases n with
  | zero =>
    have h : a = 0 := ha
    exact ⟨0,(B P E 0).zero_mem, (map_zero _).trans h.symm⟩
  | succ n =>
    obtain ⟨v,hv⟩ := ha
    obtain ⟨w,hw⟩ := Fsurj P g hg n v
    exact ⟨D P E n w,⟨w,rfl⟩,by rw [← commute, hw, hv]⟩

def Conn (n : ℕ) (q : Ext P Q n) (k : Ext P K (n+1)) : Prop :=
  ∃ (qz : Cocycle P Q n) (e : Fin (P.rank n) → E.Carrier)
    (kz : Cocycle P K (n+1)),
    Quot.mk (CohomRel P Q n) qz = q ∧
    F P g n e = qz.val ∧ F P f (n+1) kz.val = D P E n e ∧
    Quot.mk (CohomRel P K (n+1)) kz = k

include hf in
lemma inj0 (k : Ext P K 0) :
    extMap P f 0 k = extZero P E 0 → k = extZero P K 0 := by
  induction k using Quot.ind with
  | _ a =>
    rw [qmapzero, qzero]
    intro h
    change F P f 0 a.val = 0 at h
    change a.val = 0
    exact Finj P f hf 0 (h.trans (map_zero _).symm)

include hf hg hex in
lemma conn_total (n : ℕ) (q : Ext P Q n) : ∃ k, Conn P f g n q k := by
  induction q using Quot.ind with
  | _ a =>
    obtain ⟨e,he⟩ := Fsurj P g hg n a.val
    have h : F P g (n+1) (D P E n e) = 0 := by rw [← commute, he, zval]
    obtain ⟨k,hk⟩ := (Fexact P f g hex (n+1) _).mp h
    have hkz : D P K (n+1) k = 0 := by
      apply Finj P f hf (n+2)
      rw [← commute, hk, square, map_zero]
    exact ⟨Quot.mk _ (cz P K (n+1) k hkz), a,e,cz P K (n+1) k hkz,rfl,he,hk,rfl⟩

include hf hg hex in
lemma conn_unique (n : ℕ) (q : Ext P Q n) (k1 k2 : Ext P K (n+1)) :
    Conn P f g n q k1 → Conn P f g n q k2 → k1 = k2 := by
  rintro ⟨a,e,k,ha,he,hk,rfl⟩ ⟨a',e',k',ha',he',hk',rfl⟩
  have h : a.val - a'.val ∈ B P Q n := (qeq P Q n a a').mp (ha.trans ha'.symm)
  obtain ⟨b,hb,hgb⟩ := liftB P g hg n _ h
  have h0 : F P g n (e - e' - b) = 0 := by rw [map_sub, map_sub, he, he', hgb, sub_self]
  obtain ⟨v,hv⟩ := (Fexact P f g hex n _).mp h0
  apply (qeq P K (n+1) k k').mpr
  refine ⟨v, ?_⟩
  apply Finj P f hf (n+1)
  rw [← commute, hv, map_sub, map_sub, B_cycle P E n b hb, sub_zero, map_sub, hk, hk']

include hf hg hex in
lemma exact_E (n : ℕ) (e : Ext P E n) :
    extMap P g n e = extZero P Q n ↔ ∃ k : Ext P K n, extMap P f n k = e := by
  induction e using Quot.ind with
  | _ a =>
    rw [qmapzero]
    constructor
    · intro h
      obtain ⟨b,hb,hgb⟩ := liftB P g hg n _ h
      obtain ⟨k,hk⟩ := (Fexact P f g hex n (a.val-b)).mp (by rw [map_sub, hgb, sub_self])
      have hkc : D P K n k = 0 := by
        apply Finj P f hf (n+1)
        rw [← commute, hk, map_sub, zval, B_cycle P E n b hb, sub_zero, map_zero]
      refine ⟨Quot.mk _ (cz P K n k hkc), (qmap_eq P f n _ a).mpr ?_⟩
      change F P f n k - a.val ∈ _
      rw [hk]
      have h' : a.val - b - a.val = -b := by abel
      rw [h']
      exact (B P E n).neg_mem hb
    · rintro ⟨k,hk⟩
      induction k using Quot.ind with
      | _ v =>
        have h := (qmap_eq P f n v a).mp hk
        have hb := map_B P g n _ h
        rw [map_sub, FGzero P f g hex, zero_sub] at hb
        exact (B P Q n).neg_mem_iff.mp hb

include hex in
lemma exact_Q (n : ℕ) (q : Ext P Q n) :
    Conn P f g n q (extZero P K (n+1)) ↔
    ∃ e : Ext P E n, extMap P g n e = q := by
  constructor
  · rintro ⟨a,e,k,rfl,he,hk,hk0⟩
    obtain ⟨v,hv⟩ := (qzero P K (n+1) k).mp hk0
    have hc : D P E n (e - F P f n v) = 0 := by
      rw [map_sub, commute, hv, hk, sub_self]
    refine ⟨Quot.mk _ (cz P E n _ hc), (qmap_eq P g n _ a).mpr ?_⟩
    change F P g n (e-F P f n v) - a.val ∈ _
    rw [map_sub, FGzero P f g hex, sub_zero, he, sub_self]
    exact (B P Q n).zero_mem
  · rintro ⟨e,rfl⟩
    induction e using Quot.ind with
    | _ a =>
      refine ⟨mapCocycle P g n a, a.val, cz P K (n+1) 0 (map_zero _), rfl, rfl, ?_, rfl⟩
      change F P f (n+1) 0 = D P E n a.val
      rw [map_zero, zval]

include hex in
lemma exact_K (n : ℕ) (k : Ext P K (n+1)) :
    extMap P f (n+1) k = extZero P E (n+1) ↔ ∃ q : Ext P Q n, Conn P f g n q k := by
  induction k using Quot.ind with
  | _ a =>
    rw [qmapzero]
    constructor
    · rintro ⟨e,he⟩
      have hc : D P Q n (F P g n e) = 0 := by rw [commute, he, FGzero P f g hex]
      let qz := cz P Q n (F P g n e) hc
      exact ⟨Quot.mk _ qz,qz,e,a,rfl,rfl,he.symm,rfl⟩
    · rintro ⟨q,qz,e,k,hq,he,hk,ha⟩
      have h := (qeq P K (n+1) k a).mp ha
      have hb := map_B P f (n+1) _ h
      rw [map_sub, hk] at hb
      have hh : D P E n e ∈ B P E (n+1) := ⟨e,rfl⟩
      have hh' := (B P E (n+1)).sub_mem hh hb
      rwa [sub_sub_cancel] at hh'

end Exact

lemma rmzero (R : CommRingData) (r : R.Carrier) : R.mul r R.zero = R.zero :=
  by
    let _ := group (regMod R)
    exact (scalar (regMod R) r).map_zero

lemma rzmul (R : CommRingData) (r : R.Carrier) : R.mul R.zero r = R.zero :=
  (R.mul_comm _ _).trans (rmzero R r)

lemma iota_inj (W : MilnorGluingData) : Function.Injective (milnorIota W).toFun := by
  intro a b h
  exact W.pullback_inj a b (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma delta_surj (W : MilnorGluingData) : Function.Surjective (milnorDelta W).toFun := by
  intro c
  obtain ⟨a,ha⟩ := W.qX_surj c
  refine ⟨(a,W.B.zero), ?_⟩
  change W.C.add (W.qX.toFun a) (W.C.neg (W.qY.toFun W.B.zero)) = c
  rw [ha, W.qY.map_zero]
  let _ := group (regMod W.C)
  change c + -(0 : W.C.Carrier) = c
  rw [neg_zero, add_zero]

lemma milnor_exact (W : MilnorGluingData) (e : (dirSumMod (restrictMod W.piX) (restrictMod W.piY)).Carrier) :
    (milnorDelta W).toFun e = (milnorCMod W).zero ↔ ∃ k, (milnorIota W).toFun k = e := by
  let _ := group (regMod W.C)
  change W.qX.toFun e.1 - W.qY.toFun e.2 = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    exact ⟨W.pullbackLift e.1 e.2 h, Prod.ext (W.pullbackLift_piX _ _ h) (W.pullbackLift_piY _ _ h)⟩
  · rintro ⟨k,rfl⟩
    exact W.comm k

lemma conn_milnor (W : MilnorGluingData) (P : FreeResData W.R) (n : ℕ)
    (q : Ext P (milnorCMod W) n) (k : Ext P (regMod W.R) (n+1)) :
    MilnorConnectingRel W P n q k ↔ Conn P (milnorIota W) (milnorDelta W) n q k := by
  constructor
  · rintro ⟨a,e,b,h1,h2,h3,h4⟩
    exact ⟨a,e,b,h1,funext h2,funext h3,h4⟩
  · rintro ⟨a,e,b,h1,h2,h3,h4⟩
    exact ⟨a,e,b,h1,congrFun h2,congrFun h3,h4⟩

lemma ex_X (W : MilnorGluingData) :
    ∃ eX : { r : W.R.Carrier // W.piX.toFun r = W.A.zero } ≃
      { b : W.B.Carrier // W.qY.toFun b = W.C.zero },
      ∀ r, (eX r).1 = W.piY.toFun r.1 := by
  let f : { r : W.R.Carrier // W.piX.toFun r = W.A.zero } →
      { b : W.B.Carrier // W.qY.toFun b = W.C.zero } :=
    fun r => ⟨W.piY.toFun r.1, by rw [← W.comm, r.property, W.qX.map_zero]⟩
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact W.pullback_inj _ _ (a.property.trans b.property.symm) (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro b
    have h : W.qX.toFun W.A.zero = W.qY.toFun b.val := W.qX.map_zero.trans b.property.symm
    exact ⟨⟨W.pullbackLift _ _ h,W.pullbackLift_piX _ _ h⟩,Subtype.ext (W.pullbackLift_piY _ _ h)⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun _ => rfl⟩

lemma ex_Y (W : MilnorGluingData) :
    ∃ eY : { r : W.R.Carrier // W.piY.toFun r = W.B.zero } ≃
      { a : W.A.Carrier // W.qX.toFun a = W.C.zero },
      ∀ r, (eY r).1 = W.piX.toFun r.1 := by
  let f : { r : W.R.Carrier // W.piY.toFun r = W.B.zero } →
      { a : W.A.Carrier // W.qX.toFun a = W.C.zero } :=
    fun r => ⟨W.piX.toFun r.1, by rw [W.comm, r.property, W.qY.map_zero]⟩
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact W.pullback_inj _ _ (congrArg Subtype.val h) (a.property.trans b.property.symm)
  have hs : Function.Surjective f := by
    intro a
    have h : W.qX.toFun a.val = W.qY.toFun W.B.zero := a.property.trans W.qY.map_zero.symm
    exact ⟨⟨W.pullbackLift _ _ h,W.pullbackLift_piY _ _ h⟩,Subtype.ext (W.pullbackLift_piX _ _ h)⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun _ => rfl⟩

lemma ext_inj_of_vanish (P : FreeResData R) {K E Q : RMod R} (f : RLinMap K E) (g : RLinMap E Q)
    (hf : Function.Injective f.toFun) (hg : Function.Surjective g.toFun)
    (hex : ∀ e, g.toFun e = Q.zero ↔ ∃ k, f.toFun k = e)
    (n : ℕ) (h : ∀ k : Ext P K n, k = extZero P K n) :
    Function.Injective (extMap P g n) := by
  intro e1 e2 he
  induction e1 using Quot.ind with
  | _ a =>
    induction e2 using Quot.ind with
    | _ b =>
      have hh : D P E n (a.val-b.val) = 0 := by rw [map_sub,zval,zval,sub_self]
      let c := cz P E n (a.val-b.val) hh
      have hc : extMap P g n (Quot.mk _ c) = extZero P Q n := by
        rw [qmapzero]
        change F P g n (a.val-b.val) ∈ _
        rw [map_sub]
        exact (qmap_eq P g n a (mapCocycle P g n b)).mp he
      obtain ⟨k,hk⟩ := (exact_E P f g hf hg hex n _).mp hc
      rw [h k] at hk
      have h0 : extMap P f n (extZero P K n) = extZero P E n := by
        rw [extZero, qmapzero]
        change F P f n 0 ∈ _
        rw [map_zero]
        exact (B P E n).zero_mem
      rw [h0] at hk
      exact (qeq P E n a b).mpr ((qzero P E n c).mp hk.symm)

lemma part1 :
    (∀ (W : MilnorGluingData),
      -- (1a) Ideal orthogonality and trivial intersection
      (∀ r1 r2, W.piX.toFun r1 = W.A.zero → W.piY.toFun r2 = W.B.zero → W.R.mul r1 r2 = W.R.zero) ∧
      (∀ r, W.piX.toFun r = W.A.zero → W.piY.toFun r = W.B.zero → r = W.R.zero) ∧
      -- (1b) Canonical isomorphisms I_X ~ ker(qY) and I_Y ~ ker(qX)
      (∃ eX : { r : W.R.Carrier // W.piX.toFun r = W.A.zero } ≃
              { b : W.B.Carrier // W.qY.toFun b = W.C.zero },
        ∀ r, (eX r).1 = W.piY.toFun r.1) ∧
      (∃ eY : { r : W.R.Carrier // W.piY.toFun r = W.B.zero } ≃
              { a : W.A.Carrier // W.qX.toFun a = W.C.zero },
        ∀ r, (eY r).1 = W.piX.toFun r.1) ∧
      -- (1c) Full Mayer-Vietoris LES for every finite-rank free resolution P
      (∀ (P : FreeResData W.R),
        -- Injectivity at degree 0
        (∀ k : Ext P (regMod W.R) 0,
          extMap P (milnorIota W) 0 k = extZero P _ 0 → k = extZero P (regMod W.R) 0) ∧
        -- Connecting relation is total and functional, and exact at all 3 positions for every n
        (∀ n : Nat,
          (∀ q : Ext P (milnorCMod W) n,
            (∃ k, MilnorConnectingRel W P n q k) ∧
            (∀ k1 k2, MilnorConnectingRel W P n q k1 → MilnorConnectingRel W P n q k2 → k1 = k2)) ∧
          (∀ e : Ext P (dirSumMod (restrictMod W.piX) (restrictMod W.piY)) n,
            extMap P (milnorDelta W) n e = extZero P (milnorCMod W) n ↔
            ∃ k : Ext P (regMod W.R) n, extMap P (milnorIota W) n k = e) ∧
          (∀ q : Ext P (milnorCMod W) n,
            MilnorConnectingRel W P n q (extZero P (regMod W.R) (n + 1)) ↔
            ∃ e : Ext P (dirSumMod (restrictMod W.piX) (restrictMod W.piY)) n,
              extMap P (milnorDelta W) n e = q) ∧
          (∀ k : Ext P (regMod W.R) (n + 1),
            extMap P (milnorIota W) (n + 1) k = extZero P _ (n + 1) ↔
            ∃ q : Ext P (milnorCMod W) n, MilnorConnectingRel W P n q k)) ∧
        -- (1d) Derived-dual vanishing implies delta_*^n is bijective for all n >= 1
        ((∀ n : Nat, 1 ≤ n → ∀ k : Ext P (regMod W.R) n, k = extZero P (regMod W.R) n) →
          ∀ n : Nat, 1 ≤ n →
            (∀ e1 e2, extMap P (milnorDelta W) n e1 = extMap P (milnorDelta W) n e2 → e1 = e2) ∧
            (∀ q, ∃ e, extMap P (milnorDelta W) n e = q)))) := by
  intro W
  refine ⟨?_,?_,ex_X W,ex_Y W,?_⟩
  · intro r1 r2 h1 h2
    apply W.pullback_inj
    · rw [W.piX.map_mul, h1, rzmul, W.piX.map_zero]
    · rw [W.piY.map_mul, h2, rmzero, W.piY.map_zero]
  · intro r h1 h2
    exact W.pullback_inj _ _ (h1.trans W.piX.map_zero.symm) (h2.trans W.piY.map_zero.symm)
  · intro P
    have hf := iota_inj W
    have hg := delta_surj W
    have hx := milnor_exact W
    refine ⟨inj0 P (milnorIota W) hf,?_,?_⟩
    · intro n
      simp only [conn_milnor]
      exact ⟨fun q => ⟨conn_total P _ _ hf hg hx n q, conn_unique P _ _ hf hg hx n q⟩,
        exact_E P _ _ hf hg hx n, exact_Q P _ _ hx n, exact_K P _ _ hx n⟩
    · intro h n hn
      refine ⟨ext_inj_of_vanish P _ _ hf hg hx n (h n hn), ?_⟩
      intro q
      obtain ⟨k,hk⟩ := conn_total P _ _ hf hg hx n q
      rw [h (n+1) (by omega) k] at hk
      exact (exact_Q P _ _ hx n q).mp hk


section Periodic
variable (x y : R.Carrier) (hxy : R.mul x y = R.zero)

def coef (n : ℕ) : R.Carrier := if n % 2 = 0 then y else x

lemma hom_per (N : RMod R) (n : ℕ) (a : Fin 1 → N.Carrier) (i : Fin 1) :
    homDiff (periodicFreeRes R x y hxy) N n a i = N.smul (coef x y n) (a 0) := by
  change N.add (N.smul (coef x y n) (a 0)) N.zero = _
  exact (N.add_comm _ _).trans (N.zero_add _)

lemma cyc_per (N : RMod R) (n : ℕ) (a : Fin 1 → N.Carrier) :
    homDiff (periodicFreeRes R x y hxy) N n a = (fun _ => N.zero) ↔ N.smul (coef x y n) (a 0) = N.zero := by
  constructor
  · intro h
    rw [← hom_per x y hxy N n a 0, h]
  · intro h
    funext i
    exact (hom_per x y hxy N n a i).trans h

lemma bd_per (N : RMod R) (n : ℕ) (a : Fin 1 → N.Carrier) :
    IsCoboundary (periodicFreeRes R x y hxy) N n a ↔
      if n = 0 then a 0 = N.zero else ∃ v, N.smul (coef x y (n-1)) v = a 0 := by
  cases n with
  | zero =>
    change a = (fun _ => N.zero) ↔ _
    constructor
    · intro h; exact congrFun h (0 : Fin 1)
    · intro h
      funext i
      rw [Subsingleton.elim i 0, h]
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    change (∃ g : Fin 1 → N.Carrier, homDiff (periodicFreeRes R x y hxy) N n g = a) ↔ _
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨g 0, (hom_per x y hxy N n g 0).symm.trans (congrFun hg (0 : Fin 1))⟩
    · rintro ⟨v,hv⟩
      refine ⟨fun _ => v, ?_⟩
      funext i
      exact (hom_per x y hxy N n (fun _ => v) i).trans (hv.trans (congrArg a (Subsingleton.elim (0 : Fin 1) (show Fin 1 from i))))

lemma per_eq (N : RMod R) (n : ℕ) (a b : Cocycle (periodicFreeRes R x y hxy) N n) :
    Quot.mk (CohomRel (periodicFreeRes R x y hxy) N n) a = Quot.mk _ b ↔
      if n = 0 then a.val (0 : Fin 1) = b.val (0 : Fin 1) else
        ∃ v, N.smul (coef x y (n-1)) v = a.val (0 : Fin 1) - b.val (0 : Fin 1) := by
  rw [qeq, ← b_iff]
  refine (bd_per x y hxy N n (a.val-b.val)).trans ?_
  by_cases h : n = 0
  · rw [if_pos h, if_pos h]
    change a.val (0 : Fin 1) - b.val (0 : Fin 1) = 0 ↔ _
    exact sub_eq_zero
  · rw [if_neg h, if_neg h]
    rfl

lemma per_zero (N : RMod R) (n : ℕ) (a : Cocycle (periodicFreeRes R x y hxy) N n) :
    Quot.mk (CohomRel (periodicFreeRes R x y hxy) N n) a = extZero (periodicFreeRes R x y hxy) N n ↔
      if n = 0 then a.val (0 : Fin 1) = N.zero else ∃ v, N.smul (coef x y (n-1)) v = a.val (0 : Fin 1) := by
  rw [qzero, ← b_iff]
  exact bd_per x y hxy N n a.val

lemma per_vanish (N : RMod R) (n : ℕ)
    (h : ∀ u, N.smul (coef x y n) u = N.zero →
      if n = 0 then u = N.zero else ∃ v, N.smul (coef x y (n-1)) v = u) :
    ∀ k : Ext (periodicFreeRes R x y hxy) N n, k = extZero (periodicFreeRes R x y hxy) N n := by
  intro k
  induction k using Quot.ind with
  | _ a =>
    exact (per_zero x y hxy N n a).mpr (h _ ((cyc_per x y hxy N n a.val).mp a.property))

def coc (N : RMod R) (n : ℕ) (u : N.Carrier)
    (h : N.smul (coef x y n) u = N.zero) : Cocycle (periodicFreeRes R x y hxy) N n :=
  ⟨fun _ => u, (cyc_per x y hxy N n _).mpr h⟩

lemma per_equiv (N : RMod R) (n : ℕ) {T : Type}
    (p : {u : N.Carrier // N.smul (coef x y n) u = N.zero} → T)
    (hs : Function.Surjective p)
    (he : ∀ a b, p a = p b ↔
      if n = 0 then a.val = b.val else ∃ v, N.smul (coef x y (n-1)) v = a.val - b.val) :
    ∃ e : Ext (periodicFreeRes R x y hxy) N n ≃ T,
      ∀ z : Cocycle (periodicFreeRes R x y hxy) N n,
        e (Quot.mk _ z) = p ⟨z.val (0 : Fin 1), (cyc_per x y hxy N n z.val).mp z.property⟩ := by
  let g : Ext (periodicFreeRes R x y hxy) N n → T := Quot.lift
    (fun z => p ⟨z.val (0 : Fin 1), (cyc_per x y hxy N n z.val).mp z.property⟩)
    (by
      intro a b hab
      apply (he _ _).mpr
      exact (per_eq x y hxy N n a b).mp (Quot.sound hab))
  refine ⟨Equiv.ofBijective g ⟨?_,?_⟩,fun _ => rfl⟩
  · intro a b h
    induction a using Quot.ind with
    | _ a =>
      induction b using Quot.ind with
      | _ b =>
        apply (per_eq x y hxy N n a b).mpr
        exact (he _ _).mp h
  · intro t
    obtain ⟨u,hu⟩ := hs t
    exact ⟨Quot.mk _ (coc x y hxy N n u.val u.property),hu⟩

lemma all_equiv (N : RMod R) (n : ℕ) {T : Type}
    (p : N.Carrier → T) (hs : Function.Surjective p)
    (hc : ∀ u, N.smul (coef x y n) u = N.zero)
    (he : ∀ a b : N.Carrier, p a = p b ↔
      if n = 0 then a = b else ∃ v, N.smul (coef x y (n-1)) v = a-b) :
    ∃ e : Ext (periodicFreeRes R x y hxy) N n ≃ T, ∀ z : Cocycle (periodicFreeRes R x y hxy) N n, e (Quot.mk _ z) = p (z.val (0 : Fin 1)) := by
  exact per_equiv x y hxy N n (fun u => p u.val)
    (fun t => by obtain ⟨u,hu⟩ := hs t; exact ⟨⟨u,hc u⟩,hu⟩)
    (fun a b => he a.val b.val)

lemma dual_vanish
    (hann_y : ∀ r, R.mul y r = R.zero → ∃ s, R.mul x s = r)
    (hann_x : ∀ r, R.mul x r = R.zero → ∃ s, R.mul y s = r)
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ k : Ext (periodicFreeRes R x y hxy) (regMod R) n, k = extZero (periodicFreeRes R x y hxy) (regMod R) n := by
  apply per_vanish
  intro u hu
  rw [if_neg (by omega : n ≠ 0)]
  change R.mul (coef x y n) u = R.zero at hu
  change ∃ v, R.mul (coef x y (n-1)) v = u
  by_cases hp : n % 2 = 0
  · rw [coef, if_pos hp] at hu
    rw [coef, if_neg (by omega : (n-1) % 2 ≠ 0)]
    exact hann_y _ hu
  · rw [coef, if_neg hp] at hu
    rw [coef, if_pos (by omega : (n-1) % 2 = 0)]
    exact hann_x _ hu

lemma dual_zero :
    ∃ e0 : Ext (periodicFreeRes R x y hxy) (regMod R) 0 ≃ {r : R.Carrier // R.mul y r = R.zero},
      ∀ z : Cocycle (periodicFreeRes R x y hxy) (regMod R) 0, (e0 (Quot.mk _ z)).val = z.val (0 : Fin 1) := by
  have h := per_equiv x y hxy (regMod R) 0 id Function.surjective_id (by
    intro a b
    change a = b ↔ a.val = b.val
    exact Subtype.ext_iff)
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun z => congrArg Subtype.val (he z)⟩

lemma periodicity (N : RMod R) (n : ℕ) (hn : 1 ≤ n) :
    ∃ ePer : Ext (periodicFreeRes R x y hxy) N (n+2) ≃ Ext (periodicFreeRes R x y hxy) N n,
      ∀ z : Cocycle (periodicFreeRes R x y hxy) N (n+2),
        ePer (Quot.mk _ z) = Quot.mk _ ⟨z.val, by
          apply (cyc_per x y hxy N n _).mpr
          have h := (cyc_per x y hxy N (n+2) z.val).mp z.property
          simpa only [coef, Nat.add_mod_right] using h⟩ := by
  let p : {u : N.Carrier // N.smul (coef x y (n+2)) u = N.zero} → Ext (periodicFreeRes R x y hxy) N n :=
    fun u => Quot.mk _ (coc x y hxy N n u.val (by simpa only [coef, Nat.add_mod_right] using u.property))
  have hc : coef x y (n+2-1) = coef x y (n-1) := by
    unfold coef
    have he : (n+2-1) % 2 = (n-1) % 2 := by omega
    rw [he]
  obtain ⟨e,he⟩ := per_equiv x y hxy N (n+2) p (by
    intro k
    induction k using Quot.ind with
    | _ z =>
      refine ⟨⟨z.val (0 : Fin 1),?_⟩,?_⟩
      · simpa only [coef, Nat.add_mod_right] using (cyc_per x y hxy N n z.val).mp z.property
      · apply congrArg (Quot.mk _)
        apply Subtype.ext
        funext i
        exact congrArg z.val (Subsingleton.elim (0 : Fin 1) (show Fin 1 from i))) (by
    intro a b
    change Quot.mk _ _ = Quot.mk _ _ ↔ _
    rw [per_eq, if_neg (by omega : n ≠ 0),if_neg (by omega : n+2 ≠ 0),hc]
    rfl)
  refine ⟨e,fun z => (he z).trans ?_⟩
  apply congrArg (Quot.mk _)
  apply Subtype.ext
  funext i
  exact congrArg z.val (Subsingleton.elim (0 : Fin 1) (show Fin 1 from i))

end Periodic

def ofRing (T : Type) [CommRing T] : CommRingData where
  Carrier := T
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add

def ofHom {T U : Type} [CommRing T] [CommRing U] (f : T →+* U) :
    RingHomData (ofRing T) (ofRing U) where
  toFun := f
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := f.map_add
  map_mul := f.map_mul

abbrev Poly := Polynomial (ZMod 2)
noncomputable def ev0 : Poly →+* ZMod 2 := Polynomial.evalRingHom 0

noncomputable def Node : Subring (Poly × Poly) where
  carrier := {p | ev0 p.1 = ev0 p.2}
  zero_mem' := rfl
  one_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change ev0 a.1 = ev0 a.2 at ha
    change ev0 b.1 = ev0 b.2 at hb
    change ev0 (a.1+b.1) = ev0 (a.2+b.2)
    rw [map_add,map_add,ha,hb]
  mul_mem' := by
    intro a b ha hb
    change ev0 a.1 = ev0 a.2 at ha
    change ev0 b.1 = ev0 b.2 at hb
    change ev0 (a.1*b.1) = ev0 (a.2*b.2)
    rw [map_mul,map_mul,ha,hb]
  neg_mem' := by
    intro a ha
    change ev0 a.1 = ev0 a.2 at ha
    change ev0 (-a.1) = ev0 (-a.2)
    rw [map_neg,map_neg,ha]

lemma evC (c : ZMod 2) : ev0 (Polynomial.C c) = c := Polynomial.eval_C
lemma evX : ev0 Polynomial.X = 0 := Polynomial.eval_X

noncomputable def WX : Node →+* Poly := (RingHom.fst Poly Poly).comp Node.subtype
noncomputable def WY : Node →+* Poly := (RingHom.snd Poly Poly).comp Node.subtype

noncomputable def W0 : MilnorGluingData where
  R := ofRing Node
  A := ofRing Poly
  B := ofRing Poly
  C := ofRing (ZMod 2)
  piX := ofHom WX
  piY := ofHom WY
  qX := ofHom ev0
  qY := ofHom ev0
  comm := fun r => r.property
  qX_surj c := ⟨Polynomial.C c, evC c⟩
  qY_surj c := ⟨Polynomial.C c, evC c⟩
  pullback_inj _ _ h1 h2 := Subtype.ext (Prod.ext h1 h2)
  pullbackLift a b h := ⟨(a,b),h⟩
  pullbackLift_piX := fun _ _ _ => rfl
  pullbackLift_piY := fun _ _ _ => rfl

noncomputable def xx : Node := ⟨(Polynomial.X,0),by change ev0 Polynomial.X = ev0 0; rw [evX,map_zero]⟩
noncomputable def yy : Node := ⟨(0,Polynomial.X),by change ev0 0 = ev0 Polynomial.X; rw [evX,map_zero]⟩

lemma xy0 : W0.R.mul xx yy = W0.R.zero := by
  change xx * yy = 0
  apply Subtype.ext
  apply Prod.ext
  · change Polynomial.X * (0 : Poly) = 0
    rw [mul_zero]
  · change (0 : Poly) * Polynomial.X = 0
    rw [zero_mul]

lemma xx_ne : xx ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero (congrArg (fun z : Node => z.val.1) h)

lemma yy_ne : yy ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero (congrArg (fun z : Node => z.val.2) h)

lemma annY (r : Node) : yy * r = 0 ↔ r.val.2 = 0 := by
  constructor
  · intro h
    have h' : Polynomial.X * r.val.2 = 0 := congrArg (fun z : Node => z.val.2) h
    exact (mul_eq_zero.mp h').resolve_left Polynomial.X_ne_zero
  · intro h
    apply Subtype.ext
    apply Prod.ext
    · change (0 : Poly)*r.val.1 = 0
      rw [zero_mul]
    · change Polynomial.X*r.val.2 = 0
      rw [h,mul_zero]

lemma annX (r : Node) : xx * r = 0 ↔ r.val.1 = 0 := by
  constructor
  · intro h
    have h' : Polynomial.X * r.val.1 = 0 := congrArg (fun z : Node => z.val.1) h
    exact (mul_eq_zero.mp h').resolve_left Polynomial.X_ne_zero
  · intro h
    apply Subtype.ext
    apply Prod.ext
    · change Polynomial.X*r.val.1 = 0
      rw [h,mul_zero]
    · change (0 : Poly)*r.val.2 = 0
      rw [zero_mul]

lemma dvd_X_ev (p : Poly) : Polynomial.X ∣ p ↔ ev0 p = 0 := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  rfl

lemma annY_span (r : Node) (h : yy * r = 0) : ∃ s : Node, xx * s = r := by
  have hy := (annY r).mp h
  have he : ev0 r.val.1 = 0 := by
    have hh : ev0 r.val.1 = ev0 r.val.2 := r.property
    rw [hh,hy,map_zero]
  obtain ⟨p,hp⟩ := (dvd_X_ev _).mpr he
  refine ⟨⟨(p,Polynomial.C (ev0 p)),by change ev0 p = ev0 (Polynomial.C (ev0 p)); rw [evC]⟩,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hp.symm
  · change (0 : Poly) * Polynomial.C (ev0 p) = r.val.2
    rw [zero_mul,hy]

lemma annX_span (r : Node) (h : xx * r = 0) : ∃ s : Node, yy * s = r := by
  have hx := (annX r).mp h
  have he : ev0 r.val.2 = 0 := by
    have hh : ev0 r.val.2 = ev0 r.val.1 := r.property.symm
    rw [hh,hx,map_zero]
  obtain ⟨p,hp⟩ := (dvd_X_ev _).mpr he
  refine ⟨⟨(Polynomial.C (ev0 p),p),by change ev0 (Polynomial.C (ev0 p)) = ev0 p; rw [evC]⟩,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change (0 : Poly) * Polynomial.C (ev0 p) = r.val.1
    rw [zero_mul,hx]
  · exact hp.symm

lemma poly_domain : IsDomain (ofRing Poly) :=
  by
    change (1 : Poly) ≠ 0 ∧ ∀ a b : Poly, a*b = 0 → a = 0 ∨ b = 0
    exact ⟨one_ne_zero,fun _ _ => mul_eq_zero.mp⟩

lemma F2_bool : ∃ e : ZMod 2 ≃ Bool, e 0 = false ∧ e 1 = true := by
  let f : ZMod 2 → Bool := fun c => decide (c.val = 1)
  have hi : Function.Injective f := by
    intro a b h
    apply ZMod.val_injective 2
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    by_cases h1 : a.val = 1 <;> by_cases h2 : b.val = 1
    · omega
    · simp [f,h1,h2] at h
    · simp [f,h1,h2] at h
    · omega
  have hf0 : f 0 = false := by decide
  have hf1 : f 1 = true := by decide
  have hs : Function.Surjective f := by
    intro b
    cases b
    · exact ⟨0,hf0⟩
    · exact ⟨1,hf1⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,hf0,hf1⟩


lemma ev_eq (a b : Poly) : ev0 a = ev0 b ↔ ∃ v : Poly, Polynomial.X * v = a + -b := by
  rw [← sub_eq_add_neg]
  rw [← sub_eq_zero, ← map_sub, ← dvd_X_ev]
  exact ⟨fun ⟨v,hv⟩ => ⟨v,hv.symm⟩,fun ⟨v,hv⟩ => ⟨v,hv.symm⟩⟩

noncomputable abbrev PX := restrictMod W0.piX
noncomputable abbrev PY := restrictMod W0.piY
noncomputable abbrev PC := milnorCMod W0

lemma x_at_X (u : PX.Carrier) : PX.smul xx u = Polynomial.X * (show Poly from u) := rfl
lemma y_at_X (u : PX.Carrier) : PX.smul yy u = PX.zero := by
  change (0 : Poly)*(show Poly from u) = 0
  exact zero_mul _
lemma x_at_Y (u : PY.Carrier) : PY.smul xx u = PY.zero := by
  change (0 : Poly)*(show Poly from u) = 0
  exact zero_mul _
lemma y_at_Y (u : PY.Carrier) : PY.smul yy u = Polynomial.X * (show Poly from u) := rfl
lemma x_at_C (u : PC.Carrier) : PC.smul xx u = PC.zero := by
  change ev0 Polynomial.X * (show ZMod 2 from u) = 0
  rw [evX,zero_mul]
lemma y_at_C (u : PC.Carrier) : PC.smul yy u = PC.zero := by
  change ev0 0 * (show ZMod 2 from u) = 0
  rw [map_zero,zero_mul]

section Computations
variable (x y : R.Carrier) (hxy : R.mul x y = R.zero) (N : RMod R)

lemma zero_iso {T : Type} (p : N.Carrier → T) (hp : Function.Bijective p)
    (hy : ∀ u, N.smul y u = N.zero) :
    ∃ e : Ext (periodicFreeRes R x y hxy) N 0 ≃ T,
      ∀ z : Cocycle (periodicFreeRes R x y hxy) N 0, e (Quot.mk _ z) = p (z.val (0 : Fin 1)) := by
  apply all_equiv x y hxy N 0 p hp.2 hy
  intro a b
  exact hp.1.eq_iff

lemma vanish_parity (n : ℕ) (h : ∀ u, N.smul (coef x y n) u = N.zero → u = N.zero) :
    ∀ z : Ext (periodicFreeRes R x y hxy) N n, z = extZero (periodicFreeRes R x y hxy) N n := by
  apply per_vanish
  intro u hu
  rw [h _ hu]
  split
  · rfl
  · exact ⟨N.zero,(scalar N (coef x y (n-1))).map_zero⟩

lemma iso_parity (n : ℕ) (hn : n ≠ 0) {T : Type} (p : N.Carrier → T) (hp : Function.Surjective p)
    (hc : ∀ u, N.smul (coef x y n) u = N.zero)
    (he : ∀ a b : N.Carrier, p a = p b ↔ ∃ v, N.smul (coef x y (n-1)) v = a-b) :
    ∃ e : Ext (periodicFreeRes R x y hxy) N n ≃ T,
      ∀ z : Cocycle (periodicFreeRes R x y hxy) N n, e (Quot.mk _ z) = p (z.val (0 : Fin 1)) := by
  apply all_equiv x y hxy N n p hp hc
  intro a b
  rw [if_neg hn]
  exact he a b

lemma dual_nontriv_gen (hx : x ≠ R.zero) :
    ∃ u0 : Ext (periodicFreeRes R x y hxy) (regMod R) 0,
      u0 ≠ extZero (periodicFreeRes R x y hxy) (regMod R) 0 := by
  have h : (regMod R).smul (coef x y 0) x = (regMod R).zero := (R.mul_comm _ _).trans hxy
  refine ⟨Quot.mk _ (coc x y hxy _ 0 x h),?_⟩
  intro he
  exact hx ((per_zero x y hxy _ 0 _).mp he)

lemma all_trivial (hx : ∀ u, N.smul x u = N.zero) (hy : ∀ u, N.smul y u = N.zero) (n : ℕ) :
    ∃ e : Ext (periodicFreeRes R x y hxy) N n ≃ N.Carrier,
      ∀ z : Cocycle (periodicFreeRes R x y hxy) N n, e (Quot.mk _ z) = z.val (0 : Fin 1) := by
  have hc (m : ℕ) (u : N.Carrier) : N.smul (coef x y m) u = N.zero := by
    unfold coef
    split
    · exact hy u
    · exact hx u
  apply all_equiv x y hxy N n id Function.surjective_id (hc n)
  intro a b
  by_cases h : n = 0
  · rw [if_pos h]
    rfl
  · rw [if_neg h]
    change a = b ↔ ∃ v : N.Carrier, N.smul (coef x y (n-1)) v = a - b
    constructor
    · rintro rfl
      refine ⟨a,?_⟩
      rw [hc]
      exact (sub_self a).symm
    · rintro ⟨v,hv⟩
      rw [hc] at hv
      exact sub_eq_zero.mp hv.symm

lemma even_coef (n : ℕ) (h : n % 2 = 0) : coef x y n = y := if_pos h
lemma odd_coef (n : ℕ) (h : n % 2 ≠ 0) : coef x y n = x := if_neg h

lemma odd_vanish (hx : ∀ u, N.smul x u = N.zero → u = N.zero) (m : ℕ) :
    ∀ z : Ext (periodicFreeRes R x y hxy) N (2*m+1), z = extZero (periodicFreeRes R x y hxy) N (2*m+1) := by
  apply vanish_parity
  rwa [odd_coef x y _ (by omega)]

lemma even_vanish (hy : ∀ u, N.smul y u = N.zero → u = N.zero) (m : ℕ) :
    ∀ z : Ext (periodicFreeRes R x y hxy) N (2*m), z = extZero (periodicFreeRes R x y hxy) N (2*m) := by
  apply vanish_parity
  rwa [even_coef x y _ (by omega)]

lemma even_iso {T : Type} (p : N.Carrier → T) (hp : Function.Surjective p)
    (hy : ∀ u, N.smul y u = N.zero)
    (he : ∀ a b : N.Carrier, p a = p b ↔ ∃ v, N.smul x v = a-b) (m : ℕ) :
    ∃ e : Ext (periodicFreeRes R x y hxy) N (2*m+2) ≃ T,
      ∀ z : Cocycle (periodicFreeRes R x y hxy) N (2*m+2), e (Quot.mk _ z) = p (z.val (0 : Fin 1)) := by
  apply iso_parity x y hxy N _ (by omega) p hp
  · rwa [even_coef x y _ (by omega)]
  · rwa [odd_coef x y _ (by omega)]

lemma odd_iso {T : Type} (p : N.Carrier → T) (hp : Function.Surjective p)
    (hx : ∀ u, N.smul x u = N.zero)
    (he : ∀ a b : N.Carrier, p a = p b ↔ ∃ v, N.smul y v = a-b) (m : ℕ) :
    ∃ e : Ext (periodicFreeRes R x y hxy) N (2*m+1) ≃ T,
      ∀ z : Cocycle (periodicFreeRes R x y hxy) N (2*m+1), e (Quot.mk _ z) = p (z.val (0 : Fin 1)) := by
  apply iso_parity x y hxy N _ (by omega) p hp
  · rwa [odd_coef x y _ (by omega)]
  · rwa [even_coef x y _ (by omega)]

end Computations

lemma Xinj (u : PX.Carrier) (h : PX.smul xx u = PX.zero) : u = PX.zero := by
  have h' : Polynomial.X * (show Poly from u) = 0 := h
  exact (mul_eq_zero.mp h').resolve_left Polynomial.X_ne_zero

lemma Yinj (u : PY.Carrier) (h : PY.smul yy u = PY.zero) : u = PY.zero := by
  have h' : Polynomial.X * (show Poly from u) = 0 := h
  exact (mul_eq_zero.mp h').resolve_left Polynomial.X_ne_zero

lemma eqX (a b : PX.Carrier) : W0.qX.toFun a = W0.qX.toFun b ↔
    ∃ v : PX.Carrier, PX.smul xx v = @Sub.sub PX.Carrier (group PX).toSub a b := by
  exact ev_eq a b

lemma eqY (a b : PY.Carrier) : W0.qY.toFun a = W0.qY.toFun b ↔
    ∃ v : PY.Carrier, PY.smul yy v = @Sub.sub PY.Carrier (group PY).toSub a b := by
  exact ev_eq a b

lemma Xzero :
    ∃ e0 : Ext (periodicFreeRes W0.R xx yy xy0) PX 0 ≃ W0.A.Carrier,
      ∀ z : Cocycle (periodicFreeRes W0.R xx yy xy0) PX 0, e0 (Quot.mk _ z) = z.val (0 : Fin 1) :=
  zero_iso (R := W0.R) xx yy xy0 PX id Function.bijective_id y_at_X

lemma Xodd (m : ℕ) :
    ∀ z : Ext (periodicFreeRes W0.R xx yy xy0) PX (2*m+1),
      z = extZero (periodicFreeRes W0.R xx yy xy0) PX (2*m+1) :=
  odd_vanish (R := W0.R) xx yy xy0 PX Xinj m

lemma Xeven (m : ℕ) :
    ∃ e : Ext (periodicFreeRes W0.R xx yy xy0) PX (2*m+2) ≃ W0.C.Carrier,
      ∀ z : Cocycle (periodicFreeRes W0.R xx yy xy0) PX (2*m+2),
        e (Quot.mk _ z) = W0.qX.toFun (z.val (0 : Fin 1)) :=
  even_iso (R := W0.R) xx yy xy0 PX W0.qX.toFun W0.qX_surj y_at_X eqX m

lemma Yzero : ∀ z : Ext (periodicFreeRes W0.R xx yy xy0) PY 0,
    z = extZero (periodicFreeRes W0.R xx yy xy0) PY 0 :=
  even_vanish (R := W0.R) xx yy xy0 PY Yinj 0

lemma Yodd (m : ℕ) :
    ∃ e : Ext (periodicFreeRes W0.R xx yy xy0) PY (2*m+1) ≃ W0.C.Carrier,
      ∀ z : Cocycle (periodicFreeRes W0.R xx yy xy0) PY (2*m+1),
        e (Quot.mk _ z) = W0.qY.toFun (z.val (0 : Fin 1)) :=
  odd_iso (R := W0.R) xx yy xy0 PY W0.qY.toFun W0.qY_surj x_at_Y eqY m

lemma Yeven (m : ℕ) :
    ∀ z : Ext (periodicFreeRes W0.R xx yy xy0) PY (2*m+2),
      z = extZero (periodicFreeRes W0.R xx yy xy0) PY (2*m+2) := by
  have h := even_vanish (R := W0.R) xx yy xy0 PY Yinj (m+1)
  have he : 2*(m+1) = 2*m+2 := by omega
  rw [he] at h
  exact h

lemma dual_nontriv : ∃ u0 : Ext (periodicFreeRes W0.R xx yy xy0) (regMod W0.R) 0,
    u0 ≠ extZero (periodicFreeRes W0.R xx yy xy0) (regMod W0.R) 0 :=
  dual_nontriv_gen (R := W0.R) xx yy xy0 xx_ne

lemma C_all (n : ℕ) :
    ∃ e : Ext (periodicFreeRes W0.R xx yy xy0) PC n ≃ W0.C.Carrier,
      ∀ z : Cocycle (periodicFreeRes W0.R xx yy xy0) PC n,
        e (Quot.mk _ z) = z.val (0 : Fin 1) :=
  all_trivial (R := W0.R) xx yy xy0 PC x_at_C y_at_C n

lemma W_dual_vanish (n : ℕ) (hn : 1 ≤ n) :
    ∀ z : Ext (periodicFreeRes W0.R xx yy xy0) (regMod W0.R) n,
      z = extZero (periodicFreeRes W0.R xx yy xy0) (regMod W0.R) n :=
  dual_vanish (R := W0.R) xx yy xy0 annY_span annX_span n hn

lemma part3 :
    (∃ (W : MilnorGluingData) (x y : W.R.Carrier) (hxy : W.R.mul x y = W.R.zero),
      -- Smooth domain components, singular non-domain gluing
      IsDomain W.A ∧ IsDomain W.B ∧
      x ≠ W.R.zero ∧ y ≠ W.R.zero ∧ ¬ IsDomain W.R ∧
      (∀ r, W.R.mul y r = W.R.zero ↔ W.piY.toFun r = W.B.zero) ∧
      (∀ r, W.R.mul x r = W.R.zero ↔ W.piX.toFun r = W.A.zero) ∧
      (∀ r, W.R.mul y r = W.R.zero → ∃ s, W.R.mul x s = r) ∧
      (∀ r, W.R.mul x r = W.R.zero → ∃ s, W.R.mul y s = r) ∧
      let P := periodicFreeRes W.R x y hxy
      -- C is the field F_2 (2 elements, 1 != 0)
      (∃ eF2 : W.C.Carrier ≃ Bool, eF2 W.C.zero = false ∧ eF2 W.C.one = true) ∧
      -- (3a) Derived endomorphisms Ext^*_W(O_X, O_X): O_X in deg 0, 0 in odd deg, O_Z in even deg >= 2
      (∃ e0 : Ext P (restrictMod W.piX) 0 ≃ W.A.Carrier,
        ∀ z : Cocycle P (restrictMod W.piX) 0, e0 (Quot.mk _ z) = z.1 ⟨0, Nat.lt_succ_self 0⟩) ∧
      (∀ m : Nat, ∀ z : Ext P (restrictMod W.piX) (2 * m + 1),
        z = extZero P (restrictMod W.piX) (2 * m + 1)) ∧
      (∀ m : Nat, ∃ eEven : Ext P (restrictMod W.piX) (2 * m + 2) ≃ W.C.Carrier,
        ∀ z : Cocycle P (restrictMod W.piX) (2 * m + 2),
          eEven (Quot.mk _ z) = W.qX.toFun (z.1 ⟨0, Nat.lt_succ_self 0⟩)) ∧
      -- (3b) Cross-component Ext^*_W(O_X, O_Y): 0 in deg 0 and even deg >= 2, O_Z in odd deg
      (∀ z : Ext P (restrictMod W.piY) 0, z = extZero P (restrictMod W.piY) 0) ∧
      (∀ m : Nat, ∃ eOdd : Ext P (restrictMod W.piY) (2 * m + 1) ≃ W.C.Carrier,
        ∀ z : Cocycle P (restrictMod W.piY) (2 * m + 1),
          eOdd (Quot.mk _ z) = W.qY.toFun (z.1 ⟨0, Nat.lt_succ_self 0⟩)) ∧
      (∀ m : Nat, ∀ z : Ext P (restrictMod W.piY) (2 * m + 2),
        z = extZero P (restrictMod W.piY) (2 * m + 2)) ∧
      -- (3c) Derived dual Ext^*_W(O_X, O_W): non-trivial in deg 0, zero in all deg >= 1
      (∃ u0 : Ext P (regMod W.R) 0, u0 ≠ extZero P (regMod W.R) 0) ∧
      (∀ n : Nat, 1 ≤ n → ∀ k : Ext P (regMod W.R) n, k = extZero P (regMod W.R) n) ∧
      -- (3d) Ext^*_W(O_X, O_Z) ~ O_Z in every degree n >= 0
      (∀ n : Nat, ∃ eC : Ext P (milnorCMod W) n ≃ W.C.Carrier,
        ∀ z : Cocycle P (milnorCMod W) n,
          eC (Quot.mk _ z) = z.1 ⟨0, Nat.lt_succ_self 0⟩)) := by
  refine ⟨W0,xx,yy,xy0,poly_domain,poly_domain,xx_ne,yy_ne,?_,annY,annX,annY_span,annX_span,?_⟩
  · intro h
    exact (h.2 xx yy xy0).elim xx_ne yy_ne
  · exact ⟨F2_bool, Xzero, Xodd, Xeven, Yzero, Yodd, Yeven, dual_nontriv,
      W_dual_vanish, C_all⟩

end OMA.Aux_mo_338408

open OMA.S_mo_338408 OMA.Aux_mo_338408 in
theorem OMA.solution : type_of% @OMA.S_mo_338408.main := by
  refine ⟨part1,?_,part3⟩
  intro R x y hxy hy hx
  exact ⟨dual_zero x y hxy,dual_vanish x y hxy hy hx,periodicity x y hxy⟩
