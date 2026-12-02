import OMAStatements.S_mo_218458
import Mathlib
open OMA.S_mo_218458
private abbrev U := Bool × ℤ
private def s : Str U := ⟨fun x => x.1 = false, fun a x b => a.1 = true ∧ b.1 = false ∧  b.2 = (if x.1 then 2*x.2 - 2*a.2 else 2*x.2+1)⟩
private def shift (k : ℤ) (x : U) : U := (x.1, if x.1 then x.2+k else x.2)
private def ax : F 1 := .ex (.conj (.neg (.pred 0)) (.neg (.ex (.neg (.ex (.conj (.pred 0) (.conj (.rel 2 1 0) (.neg (.ex (.conj (.rel 3 0 1) (.neg (.eqv 0 2))))))))))))
private theorem sem {N} (t : Str N) (v : Fin 1 → N) : Sat t ax v ↔ ∃ a, ¬ t.P a ∧ ∀ x, ∃ b, t.P b ∧ t.R a x b ∧ ∀ y, t.R a y b → y = x := by
 classical
 simp [ax, Sat, Fin.cons, Fin.cases, Fin.addCases] <;> rfl 
private theorem inv (k : ℤ) {n} (f : F n) (v : Fin n → U) : Sat s f (shift k ∘ v) ↔ Sat s f v := by
 induction f with
 | eqv i j => change shift k (v i) = shift k (v j) ↔ v i = v j; cases h : v i with | mk p a => cases h' : v j with | mk q b => cases p <;> cases q <;> simp [shift]
 | pred i => rfl
 | rel i j l =>
   change s.R (shift k (v i)) (shift k (v j)) (shift k (v l)) ↔ s.R (v i) (v j) (v l)
   rcases v i with ⟨p,a⟩; rcases v j with ⟨q,b⟩; rcases v l with ⟨r,c⟩
   cases p <;> cases q <;> cases r <;> simp [s, shift] <;> omega
 | neg f ih => exact not_congr (ih v)
 | conj f g ih jh => exact and_congr (ih v) (jh v)
 | ex f ih =>
   have h (x : U) : shift k ∘ Fin.cons x v = Fin.cons (shift k x) (shift k ∘ v) := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
   constructor
   · rintro ⟨⟨p,a⟩,hx⟩
     let z : U := shift (-k) (p,a)
     have hz : shift k z = (p,a) := by cases p <;> simp [z, shift]
     refine ⟨z, (ih _).mp ?_⟩
     rwa [h,hz]
   · rintro ⟨z,hz⟩
     exact ⟨shift k z, h z ▸ (ih _).mpr hz⟩

theorem OMA.solution : type_of% @OMA.S_mo_218458.main := by
 classical
 let φ : F 1 := .pred 0
 let X : Set U := fun x => x.1 = true
 have inf (p : Bool) : (setOf (fun x : U => x.1 = p)).Infinite := by
   apply Set.infinite_of_injective_forall_mem (f := fun z : ℤ => (p,z))
   · intro a b h; exact congrArg Prod.snd h
   · intro; rfl
 refine ⟨{ax}, φ, U, s, ?_, inf false, ?_, Order.succ Cardinal.aleph0, Cardinal.aleph0, le_rfl, le_of_lt (Order.lt_succ _), ?_⟩
 · refine ⟨inferInstance, ?_⟩; intro f hf v; obtain rfl : f = ax := hf
   apply (sem _ _).2
   refine ⟨(true,0), by simp [s], ?_⟩
   rintro ⟨p,a⟩; refine ⟨(false, if p then 2*a else 2*a+1), rfl, ?_, ?_⟩
   · cases p <;> simp [s]
   · rintro ⟨q,b⟩ h; cases p <;> cases q <;> simp_all [s] <;> omega
 · intro n ψ h0 hn
   let Q := fun j => ∃ z : ℤ, (true,z) ∈ D s (ψ j)
   have he : ∃ j, Q j := ⟨n,0,by rw [hn]; trivial⟩
   let m := Nat.find he
   have hm : Q m := Nat.find_spec he
   have nz : m ≠ 0 := by rintro h; obtain ⟨z,hz⟩ := hm; rw [h,h0] at hz; contradiction
   have mn : m ≤ n := Nat.find_min' he ⟨0,by rw [hn]; trivial⟩
   obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero nz
   have prev : ¬ Q i := Nat.find_min he (by change i < m; omega)
   rw [hi] at hm
   obtain ⟨a,ha⟩ := hm
   refine ⟨i, by omega, X, inf true, ?_, ?_⟩
   · rintro ⟨p,b⟩ hp; change p = true at hp; subst p
     have h := (inv (b-a) (ψ (i+1)) (fun _ => (true,a))).2 ha
     change Sat s (ψ (i+1)) (fun _ => (true,b))
     simpa [Function.comp_def,shift] using h
   · rintro ⟨p,b⟩ hp ⟨q,c⟩ hq l f v hv; change p = true at hp; change q = true at hq; subst p; subst q
     have h : shift (c-b) ∘ Fin.cons (true,b) v = Fin.cons (true,c) v := by
       funext j; refine Fin.cases ?_ (fun t => ?_) j
       · simp [shift]
       · rcases ht : v t with ⟨r,d⟩; cases r
         · simp [ht,shift]
         · exact False.elim (prev ⟨d,ht ▸ hv t⟩)
     exact (h ▸ inv (c-b) f (Fin.cons (true,b) v)).symm
 · rintro ⟨N,t,hT,hN,hφ⟩
   obtain ⟨a,_,h⟩ := (sem t _).1 (hT.2 ax (by simp) (fun _ => hT.1.some))
   choose b hb hr hu using h
   have hin : Function.Injective (fun x => (⟨b x,hb x⟩ : D t φ)) := by
     intro x y e; apply hu y x; rw [← show b x = b y from congrArg Subtype.val e]; exact hr x
   have le := Cardinal.mk_le_of_injective hin
   rw [hN,hφ] at le
   exact (not_le_of_gt (Order.lt_succ _)) le
