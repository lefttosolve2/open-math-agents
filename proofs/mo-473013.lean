import OMAStatements.S_mo_473013
import Mathlib
open OMA.S_mo_473013
private def ev (f : P) (b : ℝ) := f.1*b+f.2
private theorem linearN (j : Side) (b t : ℝ) (h d c : P) : N j (b • h+t • d-c) = b*N j h+t*N j d-N j c := by
  rcases j with ⟨k,z⟩
  cases z <;> fin_cases k <;> simp [N, sg, smul_eq_mul, Prod.smul_fst, Prod.smul_snd] <;> ring
private theorem linearM (j : Side) (b t : ℝ) (h d c : P) : M j (b • h+t • d-c) = b*M j h+t*M j d-M j c := by
  rcases j with ⟨k,z⟩
  fin_cases k <;> simp [M, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
private theorem hitTime (s : ℕ → Side) (i : ℕ) (h d : P) (b t : ℝ) (hd : 0 < N (s i) d) : N (s i) (b • h+t • d-center s i) = 1 ↔ t = ev (timeForm s h d i) b := by
 rw [linearN]; unfold ev timeForm; dsimp; constructor <;> intro H
 · field_simp [hd.ne']; linarith
 · field_simp [hd.ne'] at H; linarith
private theorem hitSide (s : ℕ → Side) (i : ℕ) (h d : P) (b : ℝ) : M (s i) (b • h+ev (timeForm s h d i) b • d-center s i) = ev (sideForm s h d i) b := by
 rw [linearM]; unfold ev sideForm; dsimp; ring
private theorem finiteTests (n : ℕ) (s : ℕ → Side) (h d : P) : (tests n s h d).Finite := by
 let A := fun i : Fin n => ((0,1) : P)+sideForm s h d i
 let B := fun i : Fin n => ((0,1) : P)-sideForm s h d i
 let C := fun ij : Fin n × Fin n => timeForm s h d ij.2-timeForm s h d ij.1
 apply (((Set.finite_range A).union (Set.finite_range B)).union (Set.finite_range C)).subset
 rintro f (⟨i, rfl | rfl⟩ | ⟨i,j,_,rfl⟩)
 · exact Or.inl (Or.inl ⟨i,rfl⟩)
 · exact Or.inl (Or.inr ⟨i,rfl⟩)
 · exact Or.inr ⟨(i,j),rfl⟩
private theorem elimOffset (F : Set P) (hf : F.Finite) : compatible F ↔ ∃ b, ∀ f ∈ F, 0 < ev f b := by
 classical
 let L := (fun f : P => -f.2/f.1) '' {f ∈ F | 0 < f.1}
 let U := (fun f : P => -f.2/f.1) '' {f ∈ F | f.1 < 0}
 have hL : L.Finite := (hf.subset (by intro x hx; exact hx.1)).image _
 have hU : U.Finite := (hf.subset (by intro x hx; exact hx.1)).image _
 constructor
 · rintro ⟨hc,hp⟩
   have h : ∀ l ∈ L, ∀ u ∈ U, l < u := by
    rintro _ ⟨f,⟨hf',hf1⟩,rfl⟩ _ ⟨g,⟨hg,hg1⟩,rfl⟩; exact hp _ hf' _ hg hf1 hg1
   have sep : ∃ b : ℝ, (∀ l ∈ L, l < b) ∧ ∀ u ∈ U, b < u := by
    by_cases hl : L.Nonempty
    · obtain ⟨l,hlm,hlmax⟩ := Set.exists_max_image L id hL hl
      by_cases hu : U.Nonempty
      · obtain ⟨u,hum,humin⟩ := Set.exists_min_image U id hU hu
        obtain ⟨b,hb,hb'⟩ := exists_between (h l hlm u hum)
        exact ⟨b,fun x hx => lt_of_le_of_lt (hlmax x hx) hb,fun x hx => lt_of_lt_of_le hb' (humin x hx)⟩
      · exact ⟨l+1,fun x hx => lt_of_le_of_lt (by simpa only [id_eq] using hlmax x hx) (by linarith),fun x hx => (hu ⟨x,hx⟩).elim⟩
    · by_cases hu : U.Nonempty
      · obtain ⟨u,hum,humin⟩ := Set.exists_min_image U id hU hu
        exact ⟨u-1,fun x hx => (hl ⟨x,hx⟩).elim,fun x hx => lt_of_lt_of_le (by linarith) (by simpa only [id_eq] using humin x hx)⟩
      · exact ⟨0,fun x hx => (hl ⟨x,hx⟩).elim,fun x hx => (hu ⟨x,hx⟩).elim⟩
   obtain ⟨b,bl,bu⟩ := sep; refine ⟨b,?_⟩; intro f hm; unfold ev
   rcases lt_trichotomy f.1 0 with hn|hz|hp'
   · have hx := (lt_div_iff_of_neg hn).mp (bu _ ⟨f,⟨hm,hn⟩,rfl⟩); linarith
   · simpa [hz] using hc f hm hz
   · have hx := (div_lt_iff₀ hp').mp (bl _ ⟨f,⟨hm,hp'⟩,rfl⟩); linarith
 · rintro ⟨b,hb⟩; constructor
   · intro f hm hz; simpa [ev,hz] using hb f hm
   · intro f hf' g hg hp hn; apply lt_trans (b := b)
     · apply (div_lt_iff₀ hp).mpr; have hx := hb f hf'; unfold ev at hx; linarith
     · apply (lt_div_iff_of_neg hn).mpr; have hx := hb g hg; unfold ev at hx; linarith
private theorem posTests (n : ℕ) (s : ℕ → Side) (h d : P) (b : ℝ) :
 (∀ f ∈ tests n s h d, 0 < ev f b) ↔ (StrictMono (fun i : Fin n => ev (timeForm s h d i) b) ∧ ∀ i : Fin n, -1 < ev (sideForm s h d i) b ∧ ev (sideForm s h d i) b < 1) := by
 constructor
 · intro hh; constructor
   · intro i j hij; have hx := hh _ (Or.inr ⟨i,j,hij,rfl⟩); simp [ev] at *; linarith
   · intro i; have ha := hh _ (Or.inl ⟨i,Or.inl rfl⟩); have hb := hh _ (Or.inl ⟨i,Or.inr rfl⟩); simp [ev] at *; constructor <;> linarith
 · rintro ⟨ht,hs⟩ f (⟨i,rfl|rfl⟩|⟨i,j,hij,rfl⟩)
   · have hx := (hs i).1; simp [ev] at *; linarith
   · have hx := (hs i).2; simp [ev] at *; linarith
   · have hx := ht hij; simp [ev] at *; linarith
private theorem finiteEnd (n : ℕ) (s : ℕ → Side) (h d : P) (a e : ℝ) : (endpointTests n s h d a e).Finite :=
 ((Set.finite_range _).union (Set.finite_range _)).union ((Set.finite_range _).union (Set.finite_range _))
private theorem roomTest (c h d : P) (a b : ℝ) : (∀ j, 0 < ev (margin c h d a j) b) ↔ b • h + a • d ∈ room c := by
 change _ ↔ ∀ j, N j (b • h + a • d - c) < 1
 constructor <;> intro H j <;> specialize H j <;> simp [linearN,ev,margin] at * <;> linarith
private theorem endTest (n : ℕ) (s : ℕ → Side) (h d : P) (a e b : ℝ) :
 (∀ f ∈ endpointTests n s h d a e, 0 < ev f b) ↔ b • h + a • d ∈ room 0 ∧ b • h + e • d ∈ room (center s n) ∧ ∀ i : Fin n, a < ev (timeForm s h d i) b ∧ ev (timeForm s h d i) b < e := by
 rw [← roomTest, ← roomTest]; constructor
 · intro hh; refine ⟨fun j => hh _ (Or.inl (Or.inl ⟨j,rfl⟩)),fun j => hh _ (Or.inl (Or.inr ⟨j,rfl⟩)),?_⟩
   intro i; have ha := hh _ (Or.inr (Or.inl ⟨i,rfl⟩)); have he := hh _ (Or.inr (Or.inr ⟨i,rfl⟩)); simp [ev] at *; constructor <;> linarith
 · rintro ⟨ha,he,ht⟩ f ((⟨j,rfl⟩|⟨j,rfl⟩)|(⟨i,rfl⟩|⟨i,rfl⟩))
   · exact ha j
   · exact he j
   · have hx := (ht i).1; simp [ev] at *; linarith
   · have hx := (ht i).2; simp [ev] at *; linarith

theorem OMA.solution : type_of% @OMA.S_mo_473013.main := by
 intro w _; constructor
 · rintro ⟨n,s,hg,h,d,b,a,e,t,hh,ha,hp,hq,ht,hs⟩
   have hd : ∀ i : Fin n, 0 < N (s i) d := fun i => (hs i).2.2.1
   have he : t = (fun i : Fin n => ev (timeForm s h d i) b) := funext fun i => (hitTime _ _ _ _ _ _ (hd i)).mp (hs i).2.2.2.1
   subst t
   rw [hg.2] at hq
   refine ⟨n,s,hg,h,d,a,e,hh,ha,hd,(elimOffset _ ((finiteTests ..).union (finiteEnd ..))).mpr ⟨b,?_⟩⟩
   intro f hf; rcases hf with hf|hf
   · apply (posTests n s h d b).mpr _ f hf
     refine ⟨ht,?_⟩; intro i; rw [← hitSide]; exact (hs i).2.2.2.2
   · apply (endTest n s h d a e b).mpr _ f hf
     exact ⟨hp,hq, fun i => ⟨(hs i).1,(hs i).2.1⟩⟩
 · rintro ⟨n,s,hg,h,d,a,e,hh,ha,hd,hc⟩
   obtain ⟨b,hb⟩ := (elimOffset _ ((finiteTests ..).union (finiteEnd ..))).mp hc
   obtain ⟨ht,hs⟩ := (posTests n s h d b).mp (fun f hf => hb f (Or.inl hf))
   obtain ⟨hp,hq,he⟩ := (endTest n s h d a e b).mp (fun f hf => hb f (Or.inr hf))
   rw [← hg.2] at hq
   refine ⟨n,s,hg,h,d,b,a,e,_,hh,ha,hp,hq,ht,?_⟩
   intro i; refine ⟨(he i).1,(he i).2,hd i,(hitTime _ _ _ _ _ _ (hd i)).mpr rfl,?_⟩
   rw [hitSide]; exact hs i
