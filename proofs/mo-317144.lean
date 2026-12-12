import OMAStatements.S_mo_317144
import Mathlib

open OMA.S_mo_317144

namespace OMA.P_mo_317144

section
variable {K L : Type} [CommRing K] [AddCommGroup L] [Module K L]

lemma liftSup {J : Type} (P : J → Submodule K L) (T : Submodule K L)
    (f : L →ₗ[K] L) (h : ∀ j, P j ≤ T.comap f) : (⨆ j, P j) ≤ T.comap f :=
  iSup_le h

lemma liftIf (G T : Submodule K L) (f : L →ₗ[K] L) (p : Prop) [Decidable p]
    (h : p → G ≤ T.comap f) : (if p then G else ⊥) ≤ T.comap f := by
  split
  · rename_i hp
    exact h hp
  · exact bot_le

def filtration (G : ℤ → Submodule K L) (n : ℤ) :=
  ⨆ k : ℤ, if n ≤ k then G k else ⊥

lemma bracketFil (br : L →ₗ[K] L →ₗ[K] L) (G : ℤ → Submodule K L)
    (h : ∀ i j, ∀ u ∈ G i, ∀ v ∈ G j, br u v ∈ G (i+j))
    (a b c : ℤ) (hc : ∀ i ≥ a, ∀ j ≥ b, c ≤ i+j ∨ ∀ u ∈ G i, ∀ v ∈ G j, br u v = 0)
    {u v : L} (hu : u ∈ filtration G a) (hv : v ∈ filtration G b) :
    br u v ∈ filtration G c := by
  change u ∈ (filtration G c).comap (br.flip v)
  refine liftSup _ (filtration G c) (br.flip v) (fun i => liftIf _ _ _ _ fun hi x hx => ?_) hu
  change v ∈ (filtration G c).comap (br x)
  refine liftSup _ (filtration G c) (br x) (fun j => liftIf _ _ _ _ fun hj y hy => ?_) hv
  change br x y ∈ filtration G c
  rcases hc i hi j hj with hij | hz
  · exact le_iSup (fun k : ℤ => if c ≤ k then G k else ⊥) (i+j)
      (by simpa [hij] using h i j x hx y hy)
  · rw [hz x hx y hy]
    exact Submodule.zero_mem _

lemma fullFil (G : ℤ → Submodule K L) (n : ℤ) (ht : (⨆ k, G k) = ⊤)
    (hz : ∀ k < n, G k = ⊥) : filtration G n = ⊤ := by
  apply top_unique
  rw [← ht]
  apply iSup_le
  intro k
  by_cases hk : n ≤ k
  · exact (by simpa [filtration, hk] using le_iSup (fun j : ℤ => if n ≤ j then G j else ⊥) k)
  · rw [hz k (lt_of_not_ge hk)]
    exact bot_le

lemma zeroFil (G : ℤ → Submodule K L) (n : ℤ)
    (hz : ∀ k ≥ n, G k = ⊥) : filtration G n = ⊥ := by
  apply le_antisymm (iSup_le fun k => ?_) bot_le
  split
  · rename_i hk
    rw [hz k hk]
  · exact le_rfl

lemma gen_closed (br : L →ₗ[K] L →ₗ[K] L) (x y : L) :
    x ∈ lieSubgen K L br x y ∧ y ∈ lieSubgen K L br x y ∧
    ∀ u ∈ lieSubgen K L br x y, ∀ v ∈ lieSubgen K L br x y, br u v ∈ lieSubgen K L br x y := by
  simp only [lieSubgen, Submodule.mem_sInf, Set.mem_setOf_eq]
  exact ⟨fun _ h => h.1, fun _ h => h.2.1, fun u hu v hv S h => h.2.2 u (hu S h) v (hv S h)⟩

end

def basisVec {n : ℕ} (i : Fin n) : Fin n → ℚ := fun j => if j = i then 1 else 0

lemma generated {n : ℕ} (S : Submodule ℚ (Fin n → ℚ)) (h : ∀ i, basisVec i ∈ S) :
    S = ⊤ := by
  apply top_unique
  intro x _
  have hx := Submodule.sum_mem S (fun i (_ : i ∈ Finset.univ) => S.smul_mem (x i) (h i))
  convert hx using 1
  funext i
  simp [basisVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]

lemma central_mem {L : Type} [AddCommGroup L] [Module ℚ L]
    (br : L →ₗ[ℚ] L →ₗ[ℚ] L) (n : ℕ) (u v : L)
    (h : v ∈ lowerCentral ℚ L br n) : br u v ∈ lowerCentral ℚ L br (n+1) :=
  Submodule.subset_span ⟨u, v, h, rfl⟩

lemma central_le {L : Type} [AddCommGroup L] [Module ℚ L]
    (br : L →ₗ[ℚ] L →ₗ[ℚ] L) (n : ℕ) (S : Submodule ℚ L)
    (h : ∀ u v, v ∈ lowerCentral ℚ L br n → br u v ∈ S) :
    lowerCentral ℚ L br (n+1) ≤ S :=
  by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,hv,rfl⟩
    exact h u v hv

def coordKer {n : ℕ} (i : Fin n) : Submodule ℚ (Fin n → ℚ) :=
  (LinearMap.proj i).ker

lemma mem_coordKer {n : ℕ} {i : Fin n} {v : Fin n → ℚ} :
    v ∈ coordKer i ↔ v i = 0 := Iff.rfl

lemma unscale {L : Type} [AddCommGroup L] [Module ℚ L] (S : Submodule ℚ L)
    {c : ℚ} (hc : c ≠ 0) {x : L} (h : c • x ∈ S) : x ∈ S := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using S.smul_mem c⁻¹ h

lemma slEF : sl2Br (basisVec 0) (basisVec 1) = basisVec 2 := by
  funext i; fin_cases i <;> decide +kernel

lemma slEH : sl2Br (basisVec 0) (basisVec 2) = (-2 : ℚ) • basisVec 0 := by
  funext i; fin_cases i <;> decide +kernel

lemma slFH : sl2Br (basisVec 1) (basisVec 2) = (2 : ℚ) • basisVec 1 := by
  funext i; fin_cases i <;> decide +kernel

lemma slFE : sl2Br (basisVec 1) (basisVec 0) = (-1 : ℚ) • basisVec 2 := by
  funext i; fin_cases i <;> decide +kernel

def mat (i j : Fin 3) : Fin 3 → Fin 3 → ℚ := fun k l => basisVec i k * basisVec j l

end OMA.P_mo_317144

open OMA.P_mo_317144

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_317144.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K L _ _ _ br G hg
    refine ⟨?_, ?_, ?_⟩
    · intro a b x y hx hy
      let P := fun (p q : ℕ) => if 1 ≤ p+q then G ((p : ℤ)*a+(q : ℤ)*b) else ⊥
      let T := ⨆ p, ⨆ q, P p q
      have inc (p q : ℕ) : P p q ≤ T := le_trans (le_iSup (P p) q) (le_iSup (fun r => ⨆ s, P r s) p)
      apply sInf_le
      refine ⟨inc 1 0 (by simpa [P] using hx), inc 0 1 (by simpa [P] using hy), ?_⟩
      intro u hu v hv
      change u ∈ Submodule.comap (br.flip v) T
      refine liftSup _ T (br.flip v) (fun p => liftSup _ _ _ (fun q => liftIf _ _ _ _ fun hpq U hU => ?_)) hu
      change v ∈ Submodule.comap (br U) T
      refine liftSup _ T (br U) (fun r => liftSup _ _ _ (fun s => liftIf _ _ _ _ fun hrs V hV => ?_)) hv
      have hpos : 1 ≤ (p+r)+(q+s) := by omega
      apply inc (p+r) (q+s)
      simp only [P, if_pos hpos, Nat.cast_add]
      convert hg _ _ U hU V hV using 2 <;> ring
    · intro M ht hz
      have h (n : ℕ) : lowerCentral K L br n ≤ filtration G ((n : ℤ)+1) := by
        induction n with
        | zero =>
          rw [lowerCentral, fullFil G _ ht (fun k hk => hz k (Or.inl (by omega)))]
        | succ n ih =>
          apply Submodule.span_le.mpr
          rintro _ ⟨u,v,hv,rfl⟩
          have hu : u ∈ filtration G 1 := by
            rw [fullFil G _ ht (fun k hk => hz k (Or.inl (by omega)))]
            exact Submodule.mem_top
          exact bracketFil br G hg 1 (n+1) _ (fun i hi j hj => Or.inl (by omega)) hu (ih hv)
      exact le_antisymm ((zeroFil G ((M : ℤ)+1) (fun k hk => hz k (Or.inr (by omega)))) ▸ h M) bot_le
    · intro M ht hz hzero
      have h (n : ℕ) : OMA.S_mo_317144.derivedSeries K L br (n+1) ≤ filtration G ((n : ℤ)+1) := by
        induction n with
        | zero =>
          apply Submodule.span_le.mpr
          rintro _ ⟨u,hu,v,hv,rfl⟩
          have hall := fullFil G 0 ht (fun k hk => hz k (Or.inl hk))
          change u ∈ (⊤ : Submodule K L) at hu
          change v ∈ (⊤ : Submodule K L) at hv
          rw [← hall] at hu hv
          exact bracketFil br G hg 0 0 _ (fun i hi j hj => by
            by_cases hij : 1 ≤ i+j
            · exact Or.inl hij
            · have hi0 : i = 0 := by omega
              have hj0 : j = 0 := by omega
              simpa [hi0, hj0] using Or.inr (a := (1 : ℤ) ≤ 0) hzero) hu hv
        | succ n ih =>
          apply Submodule.span_le.mpr
          rintro _ ⟨u,hu,v,hv,rfl⟩
          exact bracketFil br G hg (n+1) (n+1) _ (fun i hi j hj => Or.inl (by omega)) (ih hu) (ih hv)
      exact le_antisymm ((zeroFil G ((M : ℤ)+1) (fun k hk => hz k (Or.inr (by omega)))) ▸ h M) bot_le
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v w
      constructor <;> (funext i; fin_cases i <;> change _ = 0 <;> simp [b2Br] <;> ring)
    · have e0 : (fun | 0 => (1 : ℚ) | _ => 0) = basisVec (0 : Fin 2) := by
        funext i; fin_cases i <;> decide +kernel
      have e1 : (fun | 1 => (1 : ℚ) | _ => 0) = basisVec (1 : Fin 2) := by
        funext i; fin_cases i <;> decide +kernel
      rw (config := { transparency := .all }) [e0, e1]
      obtain ⟨hx,hy,_⟩ := gen_closed b2Br (basisVec 0) (basisVec 1)
      apply generated
      intro i
      fin_cases i <;> assumption
    · have h : OMA.S_mo_317144.derivedSeries ℚ _ b2Br 1 ≤ coordKer 0 := by
        apply Submodule.span_le.mpr
        rintro _ ⟨u,_,v,_,rfl⟩
        exact mem_coordKer.mpr rfl
      apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
      rintro _ ⟨u,hu,v,hv,rfl⟩
      apply (Submodule.mem_bot ℚ).mpr
      funext i
      fin_cases i <;> simp [b2Br, mem_coordKer.mp (h hu), mem_coordKer.mp (h hv)]
    · have e0 : (fun | 0 => (1 : ℚ) | _ => 0) = basisVec (0 : Fin 2) := by
        funext i; fin_cases i <;> decide +kernel
      have e1 : (fun | 1 => (1 : ℚ) | _ => 0) = basisVec (1 : Fin 2) := by
        funext i; fin_cases i <;> decide +kernel
      rw (config := { transparency := .all }) [e0, e1]
      have h (n : ℕ) : iterAd b2Br (basisVec 0) n (basisVec 1) = basisVec 1 := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [iterAd, ih]
          funext i
          fin_cases i <;> norm_num [b2Br, basisVec, Fin.ext_iff]
      intro n hn
      have := congrFun ((h n).symm.trans hn) 1
      norm_num [basisVec, Fin.ext_iff] at this
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v w
      constructor <;> (funext i; fin_cases i <;> simp [heisBr] <;> ring)
    · have e0 : (fun | 0 => (1 : ℚ) | _ => 0) = basisVec (0 : Fin 3) := by
        funext i; fin_cases i <;> decide +kernel
      have e1 : (fun | 1 => (1 : ℚ) | _ => 0) = basisVec (1 : Fin 3) := by
        funext i; fin_cases i <;> decide +kernel
      rw (config := { transparency := .all }) [e0, e1]
      obtain ⟨hx,hy,hc⟩ := gen_closed heisBr (basisVec 0) (basisVec 1)
      have hz : heisBr (basisVec 0) (basisVec 1) = basisVec 2 := by
        funext i; fin_cases i <;> norm_num [heisBr, basisVec, Fin.ext_iff]
      have h := hc _ hx _ hy
      rw [hz] at h
      apply generated
      intro i
      fin_cases i <;> assumption
    · intro h
      have hv := central_mem heisBr 0 (basisVec 0) (basisVec 1) Submodule.mem_top
      rw [h] at hv
      have := congrFun ((Submodule.mem_bot ℚ).mp hv) 2
      norm_num [heisBr, basisVec, Fin.ext_iff] at this
    · have h0 : lowerCentral ℚ _ heisBr 1 ≤ coordKer 0 := central_le _ _ _ (fun _ _ _ => mem_coordKer.mpr rfl)
      have h1 : lowerCentral ℚ _ heisBr 1 ≤ coordKer 1 := central_le _ _ _ (fun _ _ _ => mem_coordKer.mpr rfl)
      apply le_antisymm (central_le _ _ _ ?_) bot_le
      intro u v hv
      apply (Submodule.mem_bot ℚ).mpr
      funext i
      fin_cases i <;> simp [heisBr, mem_coordKer.mp (h0 hv), mem_coordKer.mp (h1 hv)]
  · have hz : engelBr (basisVec 0) (basisVec 1) = basisVec 2 := by
      funext i; fin_cases i <;> norm_num [engelBr, basisVec, Fin.ext_iff]
    have hw : engelBr (basisVec 0) (basisVec 2) = basisVec 3 := by
      funext i; fin_cases i <;> norm_num [engelBr, basisVec, Fin.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v w
      constructor <;> (funext i; fin_cases i <;> simp [engelBr] <;> ring)
    · have e0 : (fun | 0 => (1 : ℚ) | _ => 0) = basisVec (0 : Fin 4) := by
        funext i; fin_cases i <;> decide +kernel
      have e1 : (fun | 1 => (1 : ℚ) | _ => 0) = basisVec (1 : Fin 4) := by
        funext i; fin_cases i <;> decide +kernel
      rw (config := { transparency := .all }) [e0, e1]
      obtain ⟨hx,hy,hc⟩ := gen_closed engelBr (basisVec 0) (basisVec 1)
      have h₂ := hz ▸ hc _ hx _ hy
      have h₃ := hw ▸ hc _ hx _ h₂
      apply generated
      intro i
      fin_cases i <;> assumption
    · intro h
      have h₂ := hz ▸ central_mem engelBr 0 (basisVec 0) (basisVec 1) Submodule.mem_top
      have h₃ := hw ▸ central_mem engelBr 1 (basisVec 0) (basisVec 2) h₂
      rw [h] at h₃
      have := congrFun ((Submodule.mem_bot ℚ).mp h₃) 3
      norm_num [basisVec, Fin.ext_iff] at this
    · have h0 (n : ℕ) : lowerCentral ℚ _ engelBr (n+1) ≤ coordKer 0 :=
        central_le _ _ _ (fun _ _ _ => mem_coordKer.mpr rfl)
      have h1 (n : ℕ) : lowerCentral ℚ _ engelBr (n+1) ≤ coordKer 1 :=
        central_le _ _ _ (fun _ _ _ => mem_coordKer.mpr rfl)
      have h2 : lowerCentral ℚ _ engelBr 2 ≤ coordKer 2 := by
        apply central_le
        intro u v hv
        exact mem_coordKer.mpr (by simp [engelBr, mem_coordKer.mp (h0 0 hv), mem_coordKer.mp (h1 0 hv)])
      apply le_antisymm (central_le _ _ _ ?_) bot_le
      intro u v hv
      apply (Submodule.mem_bot ℚ).mpr
      funext i
      fin_cases i <;> simp [engelBr, mem_coordKer.mp (h0 1 hv), mem_coordKer.mp (h1 1 hv), mem_coordKer.mp (h2 hv)]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v w
      constructor <;> (funext i; fin_cases i <;> simp [sl2Br] <;> ring)
    · have e0 : (fun | 0 => (1 : ℚ) | _ => 0) = basisVec (0 : Fin 3) := by
        funext i; fin_cases i <;> decide +kernel
      have e1 : (fun | 1 => (1 : ℚ) | _ => 0) = basisVec (1 : Fin 3) := by
        funext i; fin_cases i <;> decide +kernel
      rw (config := { transparency := .all }) [e0, e1]
      obtain ⟨hx,hy,hc⟩ := gen_closed sl2Br (basisVec 0) (basisVec 1)
      have hz : sl2Br (basisVec 0) (basisVec 1) = basisVec 2 := by
        funext i; fin_cases i <;> norm_num [sl2Br, basisVec, Fin.ext_iff]
      have h := hz ▸ hc _ hx _ hy
      apply generated
      intro i
      fin_cases i <;> assumption
    · intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [OMA.S_mo_317144.derivedSeries, ih]
        apply generated
        intro i
        have mem (u v : Fin 3 → ℚ) : sl2Br u v ∈ commSubmod ℚ _ sl2Br ⊤ :=
          Submodule.subset_span ⟨u, Submodule.mem_top, v, Submodule.mem_top, rfl⟩
        fin_cases i
        · exact unscale _ (by norm_num) (slEH ▸ mem _ _)
        · exact unscale _ (by norm_num) (slFH ▸ mem _ _)
        · exact slEF ▸ mem _ _
    · intro I hI
      by_cases hb : I = ⊥
      · exact Or.inl hb
      right
      have h : ∃ x ∈ I, x ≠ 0 := by
        by_contra! hn
        exact hb ((Submodule.eq_bot_iff _).2 hn)
      obtain ⟨x,hx,hx0⟩ := h
      have e (c : ℚ) (hc : c ≠ 0) (hm : c • basisVec 0 ∈ I) : basisVec 0 ∈ I :=
        unscale I hc hm
      have f (c : ℚ) (hc : c ≠ 0) (hm : c • basisVec 1 ∈ I) : basisVec 1 ∈ I :=
        unscale I hc hm
      have eh (he : basisVec 0 ∈ I) : basisVec 2 ∈ I :=
        unscale I (by norm_num) (slFE ▸ hI (basisVec 1) _ he)
      have hf (hh : basisVec 2 ∈ I) : basisVec 1 ∈ I :=
        unscale I (by norm_num) (slFH ▸ hI (basisVec 1) _ hh)
      have he : basisVec 0 ∈ I := by
        by_cases h1 : x 1 = 0
        · by_cases h0 : x 0 = 0
          · have h2 : x 2 ≠ 0 := by
              intro h2
              apply hx0
              funext i; fin_cases i <;> assumption
            have eq : sl2Br (basisVec 0) x = (-2 * x 2) • basisVec 0 := by
              funext i; fin_cases i <;> norm_num [sl2Br, basisVec, Fin.ext_iff, h1, Pi.smul_apply, smul_eq_mul] <;> ring
            exact e _ (mul_ne_zero (by norm_num) h2) (eq ▸ hI (basisVec 0) x hx)
          · have eq : sl2Br (basisVec 1) (sl2Br (basisVec 1) x) = (-2 * x 0) • basisVec 1 := by
              funext i; fin_cases i <;> norm_num [sl2Br, basisVec, Fin.ext_iff, Pi.smul_apply, smul_eq_mul] <;> ring
            have hf' := f _ (mul_ne_zero (by norm_num) h0) (eq ▸ hI (basisVec 1) _ (hI (basisVec 1) x hx))
            exact unscale I (by norm_num) (slEH ▸ hI (basisVec 0) _ (slEF ▸ hI (basisVec 0) _ hf'))
        · have eq : sl2Br (basisVec 0) (sl2Br (basisVec 0) x) = (-2 * x 1) • basisVec 0 := by
            funext i; fin_cases i <;> norm_num [sl2Br, basisVec, Fin.ext_iff, Pi.smul_apply, smul_eq_mul] <;> ring
          exact e _ (mul_ne_zero (by norm_num) h1) (eq ▸ hI (basisVec 0) _ (hI (basisVec 0) x hx))
      apply generated
      intro i
      have hh := eh he
      have hf' := hf hh
      fin_cases i <;> assumption
  · constructor
    · intro A B C
      constructor <;> (funext i j; simp [gl3Br] <;> ring)
    · intro A ht
      obtain ⟨hE,hF,hc⟩ := gen_closed gl3Br sl3E sl3F
      have hH := hc _ hE _ hF
      have e12 : gl3Br (gl3Br sl3E sl3F) sl3E = (3 : ℚ) • mat 1 2 := by
        funext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      have f21 : gl3Br (gl3Br sl3E sl3F) sl3F = (-6 : ℚ) • mat 2 1 := by
        funext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      have h12 := unscale _ (by norm_num) (e12 ▸ hc _ hH _ hE)
      have h21 := unscale _ (by norm_num) (f21 ▸ hc _ hH _ hF)
      let S := lieSubgen ℚ _ gl3Br sl3E sl3F
      have e01 : sl3E - mat 1 2 = mat 0 1 := by
        funext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      have f10 : sl3F - (2 : ℚ) • mat 2 1 = mat 1 0 := by
        funext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      have h01 := e01 ▸ S.sub_mem hE h12
      have h10 := f10 ▸ S.sub_mem hF (S.smul_mem 2 h21)
      have e02 : gl3Br (mat 0 1) (mat 1 2) = mat 0 2 := by
        funext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      have f20 : gl3Br (mat 2 1) (mat 1 0) = mat 2 0 := by
        funext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      have d01 : gl3Br (mat 0 1) (mat 1 0) = mat 0 0 - mat 1 1 := by
        funext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      have d12 : gl3Br (mat 1 2) (mat 2 1) = mat 1 1 - mat 2 2 := by
        funext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      have h02 := e02 ▸ hc _ h01 _ h12
      have h20 := f20 ▸ hc _ h21 _ h10
      have hd01 := d01 ▸ hc _ h01 _ h10
      have hd12 := d12 ▸ hc _ h12 _ h21
      have hA :
          A = A 0 1 • mat 0 1 + A 1 0 • mat 1 0 + A 1 2 • mat 1 2 + A 2 1 • mat 2 1 +
            A 0 2 • mat 0 2 + A 2 0 • mat 2 0 + A 0 0 • (mat 0 0 - mat 1 1) -
            A 2 2 • (mat 1 1 - mat 2 2) := by
        funext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [mat, basisVec, Fin.ext_iff, Pi.smul_apply, smul_eq_mul] <;> first | rfl | linarith [ht]
      rw [hA]
      exact S.sub_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
        (S.smul_mem _ h01) (S.smul_mem _ h10)) (S.smul_mem _ h12)) (S.smul_mem _ h21))
        (S.smul_mem _ h02)) (S.smul_mem _ h20)) (S.smul_mem _ hd01)) (S.smul_mem _ hd12)
