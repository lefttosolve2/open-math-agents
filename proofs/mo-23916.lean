import OMAStatements.S_mo_23916
import Mathlib
open Nat
private theorem exp_1 : (202000 : ZMod 622300) ^ 1 = (202000 : ZMod 622300) := by norm_num
private theorem exp_3 : (202000 : ZMod 622300) ^ 3 = (571600 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 3 = ((202000 : ZMod 622300) ^ 1) ^ 2 * 202000 := by
      have heq : 3 = 1*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (202000 : ZMod 622300) ^ 2 * 202000 := by rw [exp_1]
    _ = (571600 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_6 : (202000 : ZMod 622300) ^ 6 = (391000 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 6 = ((202000 : ZMod 622300) ^ 3) ^ 2 := by
      have heq : 6 = 3*2 := by omega
      rw [heq, pow_mul]
    _ = (571600 : ZMod 622300) ^ 2 := by rw [exp_3]
    _ = (391000 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_12 : (202000 : ZMod 622300) ^ 12 = (559000 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 12 = ((202000 : ZMod 622300) ^ 6) ^ 2 := by
      have heq : 12 = 6*2 := by omega
      rw [heq, pow_mul]
    _ = (391000 : ZMod 622300) ^ 2 := by rw [exp_6]
    _ = (559000 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_24 : (202000 : ZMod 622300) ^ 24 = (522600 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 24 = ((202000 : ZMod 622300) ^ 12) ^ 2 := by
      have heq : 24 = 12*2 := by omega
      rw [heq, pow_mul]
    _ = (559000 : ZMod 622300) ^ 2 := by rw [exp_12]
    _ = (522600 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_49 : (202000 : ZMod 622300) ^ 49 = (541500 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 49 = ((202000 : ZMod 622300) ^ 24) ^ 2 * 202000 := by
      have heq : 49 = 24*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (522600 : ZMod 622300) ^ 2 * 202000 := by rw [exp_24]
    _ = (541500 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_99 : (202000 : ZMod 622300) ^ 99 = (265700 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 99 = ((202000 : ZMod 622300) ^ 49) ^ 2 * 202000 := by
      have heq : 99 = 49*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (541500 : ZMod 622300) ^ 2 * 202000 := by rw [exp_49]
    _ = (265700 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_199 : (202000 : ZMod 622300) ^ 199 = (86500 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 199 = ((202000 : ZMod 622300) ^ 99) ^ 2 * 202000 := by
      have heq : 199 = 99*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (265700 : ZMod 622300) ^ 2 * 202000 := by rw [exp_99]
    _ = (86500 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_398 : (202000 : ZMod 622300) ^ 398 = (337100 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 398 = ((202000 : ZMod 622300) ^ 199) ^ 2 := by
      have heq : 398 = 199*2 := by omega
      rw [heq, pow_mul]
    _ = (86500 : ZMod 622300) ^ 2 := by rw [exp_199]
    _ = (337100 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_796 : (202000 : ZMod 622300) ^ 796 = (73900 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 796 = ((202000 : ZMod 622300) ^ 398) ^ 2 := by
      have heq : 796 = 398*2 := by omega
      rw [heq, pow_mul]
    _ = (337100 : ZMod 622300) ^ 2 := by rw [exp_398]
    _ = (73900 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_1593 : (202000 : ZMod 622300) ^ 1593 = (437900 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 1593 = ((202000 : ZMod 622300) ^ 796) ^ 2 * 202000 := by
      have heq : 1593 = 796*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (73900 : ZMod 622300) ^ 2 * 202000 := by rw [exp_796]
    _ = (437900 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_3187 : (202000 : ZMod 622300) ^ 3187 = (514200 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 3187 = ((202000 : ZMod 622300) ^ 1593) ^ 2 * 202000 := by
      have heq : 3187 = 1593*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (437900 : ZMod 622300) ^ 2 * 202000 := by rw [exp_1593]
    _ = (514200 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_6375 : (202000 : ZMod 622300) ^ 6375 = (559000 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 6375 = ((202000 : ZMod 622300) ^ 3187) ^ 2 * 202000 := by
      have heq : 6375 = 3187*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (514200 : ZMod 622300) ^ 2 * 202000 := by rw [exp_3187]
    _ = (559000 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_12750 : (202000 : ZMod 622300) ^ 12750 = (522600 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 12750 = ((202000 : ZMod 622300) ^ 6375) ^ 2 := by
      have heq : 12750 = 6375*2 := by omega
      rw [heq, pow_mul]
    _ = (559000 : ZMod 622300) ^ 2 := by rw [exp_6375]
    _ = (522600 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_25501 : (202000 : ZMod 622300) ^ 25501 = (541500 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 25501 = ((202000 : ZMod 622300) ^ 12750) ^ 2 * 202000 := by
      have heq : 25501 = 12750*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (522600 : ZMod 622300) ^ 2 * 202000 := by rw [exp_12750]
    _ = (541500 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_51003 : (202000 : ZMod 622300) ^ 51003 = (265700 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 51003 = ((202000 : ZMod 622300) ^ 25501) ^ 2 * 202000 := by
      have heq : 51003 = 25501*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (541500 : ZMod 622300) ^ 2 * 202000 := by rw [exp_25501]
    _ = (265700 : ZMod 622300) := by rw [pow_two]; decide
private theorem exp_102007 : (202000 : ZMod 622300) ^ 102007 = (86500 : ZMod 622300) := by
  calc
    (202000 : ZMod 622300) ^ 102007 = ((202000 : ZMod 622300) ^ 51003) ^ 2 * 202000 := by
      have heq : 102007 = 51003*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (265700 : ZMod 622300) ^ 2 * 202000 := by rw [exp_51003]
    _ = (86500 : ZMod 622300) := by rw [pow_two]; decide
private theorem base_1 : (113317 : ZMod 622301) ^ 1 = (113317 : ZMod 622301) := by norm_num
private theorem base_2 : (113317 : ZMod 622301) ^ 2 = (183655 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 2 = ((113317 : ZMod 622301) ^ 1) ^ 2 := by
      have heq : 2 = 1*2 := by omega
      rw [heq, pow_mul]
    _ = (113317 : ZMod 622301) ^ 2 := by rw [base_1]
    _ = (183655 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_5 : (113317 : ZMod 622301) ^ 5 = (475826 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 5 = ((113317 : ZMod 622301) ^ 2) ^ 2 * 113317 := by
      have heq : 5 = 2*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (183655 : ZMod 622301) ^ 2 * 113317 := by rw [base_2]
    _ = (475826 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_10 : (113317 : ZMod 622301) ^ 10 = (476349 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 10 = ((113317 : ZMod 622301) ^ 5) ^ 2 := by
      have heq : 10 = 5*2 := by omega
      rw [heq, pow_mul]
    _ = (475826 : ZMod 622301) ^ 2 := by rw [base_5]
    _ = (476349 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_21 : (113317 : ZMod 622301) ^ 21 = (471901 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 21 = ((113317 : ZMod 622301) ^ 10) ^ 2 * 113317 := by
      have heq : 21 = 10*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (476349 : ZMod 622301) ^ 2 * 113317 := by rw [base_10]
    _ = (471901 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_42 : (113317 : ZMod 622301) ^ 42 = (140951 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 42 = ((113317 : ZMod 622301) ^ 21) ^ 2 := by
      have heq : 42 = 21*2 := by omega
      rw [heq, pow_mul]
    _ = (471901 : ZMod 622301) ^ 2 := by rw [base_21]
    _ = (140951 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_84 : (113317 : ZMod 622301) ^ 84 = (224976 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 84 = ((113317 : ZMod 622301) ^ 42) ^ 2 := by
      have heq : 84 = 42*2 := by omega
      rw [heq, pow_mul]
    _ = (140951 : ZMod 622301) ^ 2 := by rw [base_42]
    _ = (224976 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_168 : (113317 : ZMod 622301) ^ 168 = (593343 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 168 = ((113317 : ZMod 622301) ^ 84) ^ 2 := by
      have heq : 168 = 84*2 := by omega
      rw [heq, pow_mul]
    _ = (224976 : ZMod 622301) ^ 2 := by rw [base_84]
    _ = (593343 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_337 : (113317 : ZMod 622301) ^ 337 = (138069 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 337 = ((113317 : ZMod 622301) ^ 168) ^ 2 * 113317 := by
      have heq : 337 = 168*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (593343 : ZMod 622301) ^ 2 * 113317 := by rw [base_168]
    _ = (138069 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_675 : (113317 : ZMod 622301) ^ 675 = (37161 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 675 = ((113317 : ZMod 622301) ^ 337) ^ 2 * 113317 := by
      have heq : 675 = 337*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (138069 : ZMod 622301) ^ 2 * 113317 := by rw [base_337]
    _ = (37161 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_1351 : (113317 : ZMod 622301) ^ 1351 = (258901 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 1351 = ((113317 : ZMod 622301) ^ 675) ^ 2 * 113317 := by
      have heq : 1351 = 675*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (37161 : ZMod 622301) ^ 2 * 113317 := by rw [base_675]
    _ = (258901 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_2703 : (113317 : ZMod 622301) ^ 2703 = (245239 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 2703 = ((113317 : ZMod 622301) ^ 1351) ^ 2 * 113317 := by
      have heq : 2703 = 1351*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (258901 : ZMod 622301) ^ 2 * 113317 := by rw [base_1351]
    _ = (245239 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_5406 : (113317 : ZMod 622301) ^ 5406 = (509277 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 5406 = ((113317 : ZMod 622301) ^ 2703) ^ 2 := by
      have heq : 5406 = 2703*2 := by omega
      rw [heq, pow_mul]
    _ = (245239 : ZMod 622301) ^ 2 := by rw [base_2703]
    _ = (509277 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_10812 : (113317 : ZMod 622301) ^ 10812 = (451949 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 10812 = ((113317 : ZMod 622301) ^ 5406) ^ 2 := by
      have heq : 10812 = 5406*2 := by omega
      rw [heq, pow_mul]
    _ = (509277 : ZMod 622301) ^ 2 := by rw [base_5406]
    _ = (451949 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_21625 : (113317 : ZMod 622301) ^ 21625 = (244174 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 21625 = ((113317 : ZMod 622301) ^ 10812) ^ 2 * 113317 := by
      have heq : 21625 = 10812*2+1 := by omega
      rw [heq, pow_add, pow_mul, pow_one]
    _ = (451949 : ZMod 622301) ^ 2 * 113317 := by rw [base_10812]
    _ = (244174 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_43250 : (113317 : ZMod 622301) ^ 43250 = (150369 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 43250 = ((113317 : ZMod 622301) ^ 21625) ^ 2 := by
      have heq : 43250 = 21625*2 := by omega
      rw [heq, pow_mul]
    _ = (244174 : ZMod 622301) ^ 2 := by rw [base_21625]
    _ = (150369 : ZMod 622301) := by rw [pow_two]; decide
private theorem base_86500 : (113317 : ZMod 622301) ^ 86500 = (151627 : ZMod 622301) := by
  calc
    (113317 : ZMod 622301) ^ 86500 = ((113317 : ZMod 622301) ^ 43250) ^ 2 := by
      have heq : 86500 = 43250*2 := by omega
      rw [heq, pow_mul]
    _ = (150369 : ZMod 622301) ^ 2 := by rw [base_43250]
    _ = (151627 : ZMod 622301) := by rw [pow_two]; decide

private theorem exp_natural_mod : 202000 ^ 102007 % 622300 = 86500 := by
  have h : ((202000 ^ 102007 : ℕ) : ZMod 622300) = (86500 : ZMod 622300) := by
    rw [Nat.cast_pow]
    exact exp_102007
  have hh := congrArg ZMod.val h
  have hv : ZMod.val (86500 : ZMod 622300) = 86500 := by decide
  simpa only [ZMod.val_natCast, hv] using hh

private theorem pow_mod_period {R : Type*} [Monoid R] (a : R) (m e : ℕ)
    (hperiod : a ^ m = 1) : a ^ e = a ^ (e % m) := by
  calc
    a ^ e = a ^ (e % m + m * (e / m)) := by rw [Nat.mod_add_div]
    _ = a ^ (e % m) * (a ^ m) ^ (e / m) := by rw [pow_add, pow_mul]
    _ = a ^ (e % m) := by rw [hperiod, one_pow, mul_one]

private theorem big_residue :
    (113317 : ZMod 622301) ^ (202000 ^ 102007) = 151627 := by
  have hp : Nat.Prime 622301 := by norm_num
  have hnonzero : (113317 : ZMod 622301) ≠ 0 := by decide
  letI : Fact (Nat.Prime 622301) := ⟨hp⟩
  have hperiod : (113317 : ZMod 622301) ^ 622300 = 1 := by
    simpa using ZMod.pow_card_sub_one_eq_one (p := 622301) hnonzero
  calc
    (113317 : ZMod 622301) ^ (202000 ^ 102007) =
      (113317 : ZMod 622301) ^ (202000 ^ 102007 % 622300) :=
        pow_mod_period _ 622300 _ hperiod
    _ = (113317 : ZMod 622301) ^ 86500 := by rw [exp_natural_mod]
    _ = 151627 := base_86500

private theorem final_result : 113317 ^ (202000 ^ 102007) % 622301 = 151627 := by
  have h : ((113317 ^ (202000 ^ 102007) : ℕ) : ZMod 622301) =
       (151627 : ZMod 622301) := by
    rw [Nat.cast_pow]
    exact big_residue
  have hh := congrArg ZMod.val h
  have hv : ZMod.val (151627 : ZMod 622301) = 151627 := by decide
  simpa only [ZMod.val_natCast, hv] using hh


theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  exact final_result
