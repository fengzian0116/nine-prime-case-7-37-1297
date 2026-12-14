import Mathlib

namespace PM411b

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && scan f k

def excluded : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, A, B, _ => (A + 1) % (A - B) != 0
  | k + 1, A, B, l =>
    let t := max l (A / (A - B)) + 1
    scan (fun j =>
      let p := t + j
      let a := A * (p - 1)
      let b := B * p
      (k != 0 && 1 < Nat.gcd a b) || excluded k a b p)
        ((A * (k + 2) + 1) / (A - B) + 1 - t)

theorem scan_false {f : ℕ → Bool} {k j : ℕ} (hj : j < k) (hf : f j = false) :
    scan f k = false := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [scan]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · rw [ih h, Bool.and_false]
    · rw [← h, hf, Bool.false_and]

theorem prod_pred_le (S : Finset ℕ) : ∏ x ∈ S, (x-1) ≤ ∏ x ∈ S, x :=
  Finset.prod_le_prod fun _ _ => Nat.sub_le _ _

/-- Bound the loss from replacing all factors by their predecessors. -/
theorem prod_loss (S : Finset ℕ) (t : ℕ) (ht : ∀ x ∈ S, t ≤ x) :
    t * (∏ x ∈ S, x) ≤ t * (∏ x ∈ S, (x-1)) + S.card * (∏ x ∈ S, x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have htq := ht q (Finset.mem_insert_self q S)
    have h := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert hq, Finset.prod_insert hq, Finset.card_insert_of_notMem hq]
    have hb := Nat.mul_le_mul htq (prod_pred_le S)
    have hc := Nat.mul_le_mul_right (t * ∏ x ∈ S, (x-1)) (show q ≤ q - 1 + 1 by omega)
    linarith only [Nat.mul_le_mul_left q h, hb, hc]

theorem greater {S : Finset ℕ} {A B : ℕ}
    (he : A * (∏ x ∈ S, (x-1)) = B * (∏ x ∈ S, x) + 1) : B < A := by
  by_contra! h
  have hle := Nat.mul_le_mul h (prod_pred_le S)
  omega

theorem gcd_le {S : Finset ℕ} {A B : ℕ}
    (he : A * (∏ x ∈ S, (x-1)) = B * (∏ x ∈ S, x) + 1) :
    Nat.gcd A B ≤ 1 := by
  apply Nat.le_of_dvd Nat.one_pos
  apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right A B) (∏ x ∈ S, x))).mp
  rw [← he]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B) _

theorem smaller {S : Finset ℕ} {A B t : ℕ}
    (ht : t ∈ S) (hp : 0 < t) (hm : ∀ x ∈ S, t ≤ x)
    (he : A * (∏ x ∈ S, (x-1)) = B * (∏ x ∈ S, x) + 1) :
    t ≤ (A * S.card + 1) / (A - B) := by
  have hgt := greater he
  have htle : t ≤ ∏ x ∈ S, x :=
    Finset.single_le_prod (f := fun x : ℕ => x) (fun x hx => hp.trans_le (hm x hx)) ht
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hgt)).mpr
  apply Nat.le_of_mul_le_mul_right _ (hp.trans_le htle)
  have hAB := Nat.sub_add_cancel hgt.le
  linarith only [htle, Nat.mul_le_mul_left A (prod_loss S t hm),
    congrArg (fun v => t * v) he,
    congrArg (fun v => t * v * (∏ x ∈ S, x)) hAB]

theorem erase_eq {S : Finset ℕ} {A B t : ℕ} (ht : t ∈ S)
    (he : A * (∏ x ∈ S, (x-1)) = B * (∏ x ∈ S, x) + 1) :
    A * (t - 1) * (∏ x ∈ S.erase t, (x-1)) = B * t * (∏ x ∈ S.erase t, x) + 1 := by
  rw [mul_assoc, mul_assoc, S.mul_prod_erase (fun x => x-1) ht,
    S.mul_prod_erase (fun x => x) ht]
  exact he

theorem lower {A B t : ℕ} (hgt : B < A) (h : B * t < A * (t - 1)) (ht : 0 < t) :
    A / (A - B) < t := by
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hgt)).mpr
  linarith only [h, congrArg (fun v => t * v) (Nat.sub_add_cancel hgt.le),
    congrArg (fun v => A * v) (Nat.sub_add_cancel ht)]

theorem divides {A B t : ℕ} (ht : 0 < t) (h : A * (t-1) = B * t + 1) :
    (A + 1) % (A - B) = 0 := by
  have hgt : B < A := by
    by_contra! h'
    have := Nat.mul_le_mul h' (Nat.sub_le t 1)
    omega
  apply Nat.mod_eq_zero_of_dvd
  refine ⟨t, ?_⟩
  linarith only [h, congrArg (fun v => t * v) (Nat.sub_add_cancel hgt.le),
    congrArg (fun v => A * v) (Nat.sub_add_cancel ht)]

theorem excluded_false (k A B l : ℕ) (S : Finset ℕ) (hc : S.card = k + 1)
    (hs : ∀ x ∈ S, l < x) (he : A * (∏ x ∈ S, (x-1)) = B * (∏ x ∈ S, x) + 1) :
    excluded k A B l = false := by
  induction k generalizing S A B l with
  | zero =>
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hc
    simp only [Finset.prod_singleton] at he
    have ht := hs t (Finset.mem_singleton_self _)
    simp [excluded, divides (by omega : 0 < t) he]
  | succ k ih =>
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let p := S.min' hS
    have hp : p ∈ S := S.min'_mem hS
    have hpm : ∀ x ∈ S, p ≤ x := fun x hx => S.min'_le x hx
    have hpl := hs p hp
    have hpp : 0 < p := by omega
    have he' := erase_eq hp he
    have hg := gcd_le he'
    have hlo := lower (greater he) (greater he') hpp
    have hhi := smaller hp hpp hpm he
    rw [hc] at hhi
    change p ≤ (A * (k + 2) + 1) / (A - B) at hhi
    have hi := ih (A * (p - 1)) (B * p) p (S.erase p)
      (by rw [Finset.card_erase_of_mem hp, hc]; omega)
      (fun x hx => lt_of_le_of_ne (hpm x (Finset.mem_of_mem_erase hx))
        (Finset.mem_erase.mp hx).1.symm) he'
    let t := max l (A / (A - B)) + 1
    have ht : t ≤ p := by unfold t; omega
    rw [excluded]
    apply scan_false (j := p - t)
    · change p - t < (A * (k + 2) + 1) / (A - B) + 1 - t
      omega
    · dsimp only
      rw [Nat.add_sub_of_le ht]
      simp [hi, Nat.not_lt.mpr hg]

theorem first : excluded 5 419904 335923 7 = true := by decide +kernel

end PM411b

open PM411b

theorem main_result (S : Finset ℕ) (hc : S.card = 9)
    (hp : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    (hs : ¬(5 ∈ S) ∧ 7 ∈ S ∧ 37 ∈ S ∧ 1297 ∈ S) :
    3 * (∏ p ∈ S, (p-1)) ≠ 2 * ((∏ p ∈ S, p) + 1) := by
  intro he
  obtain ⟨h5,h7,h37,h1297⟩ := hs
  have h37' : 37 ∈ S.erase 7 := Finset.mem_erase.mpr ⟨by decide, h37⟩
  have h1297' : 1297 ∈ (S.erase 7).erase 37 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h1297⟩⟩
  let T := ((S.erase 7).erase 37).erase 1297
  have hT : T.card = 5 + 1 := by
    unfold T
    rw [Finset.card_erase_of_mem h1297', Finset.card_erase_of_mem h37',
      Finset.card_erase_of_mem h7, hc]
  have ht : ∀ x ∈ T, 7 < x := by
    intro x hx
    have hx' : x ∈ S.erase 7 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    obtain ⟨hx7,hxS⟩ := Finset.mem_erase.mp hx'
    obtain ⟨hxp,hx5⟩ := hp x hxS
    have hne5 : x ≠ 5 := fun heq => h5 (heq ▸ hxS)
    have hne6 : x ≠ 6 := fun heq => (by decide : ¬Nat.Prime 6) (heq ▸ hxp)
    omega
  have he7 : 9 * (∏ q ∈ S.erase 7, (q-1)) = 7 * (∏ q ∈ S.erase 7, q) + 1 := by
    rw [← S.mul_prod_erase (fun q => q-1) h7, ← S.mul_prod_erase (fun q => q) h7] at he
    norm_num at he
    omega
  have hfinal : 419904 * (∏ q ∈ T, (q-1)) = 335923 * (∏ q ∈ T, q) + 1 :=
    erase_eq h1297' (erase_eq h37' he7)
  have h := excluded_false _ _ _ _ _ hT ht hfinal
  rw [first] at h
  contradiction

#print axioms main_result
