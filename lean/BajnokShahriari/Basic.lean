/-
  BajnokShahriari/Basic.lean
  Pure-Init Lean 4.36.0 formalization of core combinatorial identities,
  Kruskal-Katona representations, concatenation, pairing recursion,
  offset telescoping, exact LYM shadow inequality, and the
  complement-symmetry reduction used in the asymptotic resolution of
  the Bajnok-Shahriari (2000) and taller-range Bajnok (1998) conjectures.
-/

namespace BajnokShahriari

/-! ### Section 1: Pure-Init Binomial Coefficients and Identities -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_zero_left_succ (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h1 : binom n k = 0 := binom_eq_zero_of_lt (Nat.lt_of_succ_lt_succ h)
    have h2 : binom n (k + 1) = 0 :=
      binom_eq_zero_of_lt (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self k))
    simp [binom, h1, h2]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [binom, binom_self n, binom_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem binom_one_right : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
    simp [binom, binom_zero_right, binom_one_right n]
    omega

theorem binom_mono_left_succ (n k : Nat) : binom n k ≤ binom (n + 1) k := by
  cases k with
  | zero => simp [binom]
  | succ k => simp [binom]

theorem binom_mono_left : ∀ {m n : Nat}, m ≤ n → ∀ k : Nat, binom m k ≤ binom n k
  | _, _, h, k => by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (binom_mono_left_succ _ k)

theorem binom_pos : ∀ {n k : Nat}, k ≤ n → 0 < binom n k
  | _, 0, _ => by rw [binom_zero_right]; omega
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, k + 1, h => by
    simp [binom]
    have := binom_pos (Nat.le_of_succ_le_succ h)
    omega

theorem binom_symm : ∀ {n k : Nat}, k ≤ n → binom n (n - k) = binom n k
  | 0, 0, _ => rfl
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, 0, _ => by simp [binom_self, binom_zero_right]
  | n + 1, k + 1, h => by
    by_cases heq : k = n
    · subst heq
      simp [binom_self, binom_zero_right]
    · have hklt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_succ_le_succ h) heq
      have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      rw [hsub, binom_succ_succ, binom_succ_succ]
      have h1 : binom n (n - (k + 1)) = binom n (k + 1) := binom_symm (by omega)
      have h2 : binom n (n - (k + 1) + 1) = binom n k := by
        have : n - (k + 1) + 1 = n - k := by omega
        rw [this]
        exact binom_symm (by omega)
      rw [h1, h2, Nat.add_comm]

theorem binom_absorb_step : ∀ (n k : Nat), (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, 0 => by simp [binom_one_right, binom_zero_right]
  | n + 1, k + 1 => by
    rw [binom_succ_succ (n + 1) (k + 1)]
    have h1 := binom_absorb_step n k
    have h2 := binom_absorb_step n (k + 1)
    have hstep1 : (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2))
        = (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1)
          + (k + 2) * binom (n + 1) (k + 2) := by
      rw [Nat.mul_add, Nat.succ_mul]
    rw [hstep1, h1, h2]
    have hstep2 : (n + 1) * binom n k + binom (n + 1) (k + 1) + (n + 1) * binom n (k + 1)
        = (n + 1) * (binom n k + binom n (k + 1)) + binom (n + 1) (k + 1) := by
      rw [Nat.mul_add]
      omega
    rw [hstep2, ← binom_succ_succ n k]
    exact (Nat.succ_mul (n + 1) (binom (n + 1) (k + 1))).symm

theorem binom_ratio : ∀ (n k : Nat), (k + 1) * binom n (k + 1) = (n - k) * binom n k
  | 0, k => by simp [binom]
  | n + 1, 0 => by simp [binom_one_right, binom_zero_right]
  | n + 1, k + 1 => by
    rw [binom_absorb_step n (k + 1)]
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub, binom_succ_succ n k, Nat.mul_add]
    have h := binom_ratio n k
    have hstep : (n + 1) * binom n (k + 1)
        = (k + 1) * binom n (k + 1) + (n - k) * binom n (k + 1) := by
      by_cases hkn : k ≤ n
      · rw [← Nat.add_mul]
        have : k + 1 + (n - k) = n + 1 := by omega
        rw [this]
      · have hgt : n < k + 1 := by omega
        simp [binom_eq_zero_of_lt hgt]
    rw [hstep, h]

/-- `Δ_n(m) = binom n m - binom n (m - 1)` (with `Δ_n(0) = 1`). -/
def delta (n m : Nat) : Nat :=
  if m = 0 then 1 else binom n m - binom n (m - 1)

/-- Pascal reduction identity underlying `R_0 ≡ 0`. -/
theorem delta_pascal (n m : Nat) :
    delta (n + 1) (m + 2) = binom n (m + 2) - binom n m := by
  change binom (n + 1) (m + 2) - binom (n + 1) (m + 1) = binom n (m + 2) - binom n m
  rw [binom_succ_succ n (m + 1), binom_succ_succ n m]
  show binom n (m + 1) + binom n (m + 2) - (binom n m + binom n (m + 1)) = binom n (m + 2) - binom n m
  omega

/-- Generic finite sum `f 0 + ... + f (len - 1)`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sumRange, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- Exact hockey-stick telescoping identity for pairing decomposition. -/
theorem binom_diff_telescope (n r u : Nat) :
    ∀ d : Nat, u + d ≤ n →
      binom (n - u) (r + 1)
        = binom (n - (u + d)) (r + 1)
          + sumRange d (fun t => binom (n - (u + 1 + t)) r)
  | 0, _ => by simp [sumRange]
  | d + 1, h => by
    rw [binom_diff_telescope n r u d (by omega), sumRange]
    have h1 : n - (u + d) = (n - (u + (d + 1))) + 1 := by omega
    have h2 : n - (u + 1 + d) = n - (u + (d + 1)) := by omega
    rw [h1, h2, binom_succ_succ]
    omega

theorem binom_diff_eq_sum (n r u d : Nat) (h : u + d ≤ n) :
    binom (n - u) (r + 1) - binom (n - (u + d)) (r + 1)
      = sumRange d (fun t => binom (n - (u + 1 + t)) r) := by
  have := binom_diff_telescope n r u d h
  omega

/-! ### Section 2: Kruskal-Katona Binomial Representations -/

/-- Strictly decreasing `r`-binomial representation `[(a₁, r), (a₂, r-1), ..., (aₚ, r-p+1)]`
    with `a_j ≥ r_j ≥ 1` and `a_{j+1} < a_j`. -/
def IsKKR : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | r, (a, r') :: rest =>
      r' = r ∧ 1 ≤ r ∧ r ≤ a ∧ IsKKR (r - 1) rest ∧
      (match rest with
       | [] => True
       | (a2, _) :: _ => a2 < a)

def evalKKR : List (Nat × Nat) → Nat
  | [] => 0
  | (a, r) :: rest => binom a r + evalKKR rest

def shadowKKR : List (Nat × Nat) → Nat
  | [] => 0
  | (a, r) :: rest => binom a (r - 1) + shadowKKR rest

theorem evalKKR_append (xs ys : List (Nat × Nat)) :
    evalKKR (xs ++ ys) = evalKKR xs + evalKKR ys := by
  induction xs with
  | nil => simp [evalKKR]
  | cons hd tl ih =>
    cases hd
    simp [evalKKR, ih]
    omega

theorem shadowKKR_append (xs ys : List (Nat × Nat)) :
    shadowKKR (xs ++ ys) = shadowKKR xs + shadowKKR ys := by
  induction xs with
  | nil => simp [shadowKKR]
  | cons hd tl ih =>
    cases hd
    simp [shadowKKR, ih]
    omega

/-- Upper bound for any valid `r`-binomial representation whose head upper parameter is `< B`. -/
theorem evalKKR_lt_binom : ∀ {rep : List (Nat × Nat)} {r B : Nat},
    IsKKR r rep → r ≤ B →
    (match rep with | [] => True | (a, _) :: _ => a < B) →
    evalKKR rep < binom B r
  | [], r, B, _, hB, _ => by
    simp [evalKKR]
    exact binom_pos hB
  | (a, r') :: rest, r, B, hvalid, _, hlt => by
    obtain ⟨hr', hrpos, hra, hrest, hstep⟩ := hvalid
    subst hr'
    simp [evalKKR]
    have haB : a + 1 ≤ B := hlt
    have hrest_lt : evalKKR rest < binom a (r' - 1) := by
      cases rest with
      | nil =>
        simp [evalKKR]
        exact binom_pos (by omega)
      | cons hd2 tl2 =>
        cases hd2 with
        | mk a2 r2 =>
          exact evalKKR_lt_binom hrest (by omega) hstep
    have hmono : binom (a + 1) r' ≤ binom B r' := binom_mono_left haB r'
    have hsplit : binom (a + 1) r' = binom a (r' - 1) + binom a r' := by
      cases r' with
      | zero => omega
      | succ k => simp [binom_succ_succ]
    omega

/-- Uniqueness of Kruskal-Katona `r`-binomial representations. -/
theorem kkr_unique : ∀ {r : Nat} {rep1 rep2 : List (Nat × Nat)},
    IsKKR r rep1 → IsKKR r rep2 → evalKKR rep1 = evalKKR rep2 → rep1 = rep2
  | _, [], [], _, _, _ => rfl
  | _, [], (a, r') :: _, _, hv2, heq => by
    obtain ⟨hr', _, hra, _, _⟩ := hv2
    subst hr'
    have hpos : 0 < binom a r' := binom_pos hra
    simp [evalKKR] at heq
    omega
  | _, (a, r') :: _, [], hv1, _, heq => by
    obtain ⟨hr', _, hra, _, _⟩ := hv1
    subst hr'
    have hpos : 0 < binom a r' := binom_pos hra
    simp [evalKKR] at heq
    omega
  | _, (a1, r1) :: tl1, (a2, r2) :: tl2, hv1, hv2, heq => by
    obtain ⟨hr1, hrpos, ha1, htl1, hstep1⟩ := hv1
    obtain ⟨hr2, _, ha2, htl2, hstep2⟩ := hv2
    have hr12 : r1 = r2 := hr1.trans hr2.symm
    subst hr12
    subst hr1
    simp [evalKKR] at heq
    by_cases hlt12 : a1 < a2
    · have hbound : evalKKR ((a1, r1) :: tl1) < binom a2 r1 :=
        evalKKR_lt_binom ⟨rfl, hrpos, ha1, htl1, hstep1⟩ ha2 hlt12
      simp [evalKKR] at hbound
      omega
    · by_cases hlt21 : a2 < a1
      · have hbound : evalKKR ((a2, r1) :: tl2) < binom a1 r1 :=
          evalKKR_lt_binom ⟨rfl, hrpos, ha2, htl2, hstep2⟩ ha1 hlt21
        simp [evalKKR] at hbound
        omega
      · have haeq : a1 = a2 := by omega
        subst haeq
        have htl_eq : evalKKR tl1 = evalKKR tl2 := by omega
        have := kkr_unique htl1 htl2 htl_eq
        simp [this]

/-- Lemma 2(a): Concatenation of a valid prefix `pfx` and a valid suffix `sfx`
    whose head upper parameter is strictly below the last upper parameter of `pfx`. -/
theorem kkr_concat : ∀ {r : Nat} {pfx sfx : List (Nat × Nat)},
    IsKKR r pfx → IsKKR (r - pfx.length) sfx →
    (∀ a r', pfx.getLast? = some (a, r') →
      match sfx with | [] => True | (b, _) :: _ => b < a) →
    IsKKR r (pfx ++ sfx)
  | r, [], sfx, _, hs, _ => by
    simpa [List.length_nil] using hs
  | r, [(a, r')], sfx, hp, hs, hlink => by
    obtain ⟨hr', hrpos, hra, _, _⟩ := hp
    refine ⟨hr', hrpos, hra, ?_, ?_⟩
    · simpa [List.length_singleton] using hs
    · exact hlink a r' (by simp [List.getLast?])
  | r, (a1, r1) :: (a2, r2) :: rest, sfx, hp, hs, hlink => by
    obtain ⟨hr1, hrpos1, ha1, hrest, hstep1⟩ := hp
    refine ⟨hr1, hrpos1, ha1, ?_, hstep1⟩
    have hs' : IsKKR ((r - 1) - ((a2, r2) :: rest).length) sfx := by
      have : (r - 1) - ((a2, r2) :: rest).length
          = r - ((a1, r1) :: (a2, r2) :: rest).length := by
        simp [List.length_cons]
        omega
      rw [this]
      exact hs
    cases sfx with
    | nil => exact kkr_concat hrest hs' (fun _ _ _ => trivial)
    | cons hd sfx' => exact kkr_concat hrest hs' (fun a r' hlast => hlink a r' hlast)

/-- Explicit hockey-stick run `[(b-1, b-s), (b-2, b-s-1), ..., (b-len, b-s-len+1)]`
    representing `binom b s - binom (b - len) s` in complement index `r' = b - s`. -/
def runKKR (b s : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | len + 1 => (b - 1, b - s) :: runKKR (b - 1) s len

/-- Lemma 2(b) validity: `runKKR b s len` is a valid `(b - s)`-binomial representation. -/
theorem runKKR_valid : ∀ (b s len : Nat), 1 ≤ s → len ≤ b - s → IsKKR (b - s) (runKKR b s len)
  | _, _, 0, _, _ => trivial
  | b, s, len + 1, hs, hlen => by
    simp [runKKR, IsKKR]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have ih := runKKR_valid (b - 1) s len hs (by omega)
      have heq : b - s - 1 = b - 1 - s := by omega
      rw [heq]
      exact ih
    · cases len with
      | zero => trivial
      | succ l =>
        simp [runKKR]
        omega

/-- Lemma 2(b) evaluation: `evalKKR (runKKR b s len) = binom b s - binom (b - len) s`. -/
theorem runKKR_eval : ∀ (b s len : Nat), 1 ≤ s → len ≤ b - s →
    evalKKR (runKKR b s len) = binom b s - binom (b - len) s
  | b, s, 0, _, _ => by simp [runKKR, evalKKR]
  | b, s, len + 1, hs, hlen => by
    simp [runKKR, evalKKR]
    have hsym : binom (b - 1) (b - s) = binom (b - 1) (s - 1) := by
      have : b - 1 - (s - 1) = b - s := by omega
      rw [← this]
      exact binom_symm (by omega)
    rw [hsym, runKKR_eval (b - 1) s len hs (by omega)]
    have hb : b = (b - 1) + 1 := by omega
    have hs' : s = (s - 1) + 1 := by omega
    have hstep : binom b s = binom (b - 1) (s - 1) + binom (b - 1) s := by
      conv => lhs; rw [hb, hs']
      rw [binom_succ_succ (b - 1) (s - 1), ← hs']
    have hsub : b - (len + 1) = b - 1 - len := by omega
    rw [hstep, hsub]
    have hmono : binom (b - 1 - len) s ≤ binom (b - 1) s := binom_mono_left (by omega) s
    omega

/-- Lemma 2(b) shadow: `shadowKKR (runKKR b s len) = binom b (s + 1) - binom (b - len) (s + 1)`. -/
theorem runKKR_shadow : ∀ (b s len : Nat), 1 ≤ s → len ≤ b - s →
    shadowKKR (runKKR b s len) = binom b (s + 1) - binom (b - len) (s + 1)
  | b, s, 0, _, _ => by simp [runKKR, shadowKKR]
  | b, s, len + 1, hs, hlen => by
    simp [runKKR, shadowKKR]
    have hsym : binom (b - 1) (b - s - 1) = binom (b - 1) s := by
      have : b - 1 - s = b - s - 1 := by omega
      rw [← this]
      exact binom_symm (by omega)
    rw [hsym, runKKR_shadow (b - 1) s len hs (by omega)]
    have hb : b = (b - 1) + 1 := by omega
    have hstep : binom b (s + 1) = binom (b - 1) s + binom (b - 1) (s + 1) := by
      conv => lhs; rw [hb]
      exact binom_succ_succ (b - 1) s
    have hsub : b - (len + 1) = b - 1 - len := by omega
    rw [hstep, hsub]
    have hmono : binom (b - 1 - len) (s + 1) ≤ binom (b - 1) (s + 1) :=
      binom_mono_left (by omega) (s + 1)
    omega

/-! ### Section 3: Exact LYM Shadow Inequality for KKR Representations -/

/-- Pure-Init induction proof of the cross-multiplied LYM inequality:
    for any valid `r`-binomial representation `rep` with `evalKKR rep ≤ binom a r`,
    `r * evalKKR rep ≤ (a - r + 1) * shadowKKR rep`. -/
theorem kkr_lym : ∀ {rep : List (Nat × Nat)} {a r : Nat},
    IsKKR r rep → r ≤ a → evalKKR rep ≤ binom a r →
    r * evalKKR rep ≤ (a - r + 1) * shadowKKR rep
  | [], _, _, _, _, _ => by simp [evalKKR, shadowKKR]
  | (a1, r1) :: rest, a, r, hvalid, hra, hbound => by
    obtain ⟨hr1, hrpos, ha1, hrest, hstep⟩ := hvalid
    subst hr1
    have hle : a1 ≤ a := by
      by_cases h : a1 ≤ a
      · exact h
      · have hlt : a + 1 ≤ a1 := by omega
        have hstrict : binom a r1 < binom a1 r1 := by
          have h1 : binom (a + 1) r1 = binom a (r1 - 1) + binom a r1 := by
            cases r1 with
            | zero => omega
            | succ k => simp [binom_succ_succ]
          have h2 : 0 < binom a (r1 - 1) := binom_pos (by omega)
          have h3 : binom (a + 1) r1 ≤ binom a1 r1 := binom_mono_left hlt r1
          omega
        simp [evalKKR] at hbound
        omega
    have hrat : r1 * binom a1 r1 = (a1 - r1 + 1) * binom a1 (r1 - 1) := by
      cases r1 with
      | zero => omega
      | succ k =>
        have h := binom_ratio a1 k
        have hsub : a1 - (k + 1) + 1 = a1 - k := by omega
        rw [hsub]
        simpa using h
    by_cases heq : a1 = a
    · subst heq
      cases rest with
      | nil =>
        simp [evalKKR, shadowKKR]
        rw [hrat]
        exact Nat.le_refl _
      | cons hd tl =>
        cases hd with
        | mk a2 r2 =>
          obtain ⟨hr2, _, ha2, _, _⟩ := hrest
          subst hr2
          have hpos : 0 < binom a2 (r1 - 1) := binom_pos ha2
          simp [evalKKR] at hbound
          omega
    · have ha1_lt : a1 < a := Nat.lt_of_le_of_ne hle heq
      have htail_bound : evalKKR rest < binom a1 (r1 - 1) := by
        cases rest with
        | nil =>
          simp [evalKKR]
          exact binom_pos (by omega)
        | cons hd tl =>
          cases hd with
          | mk a2 r2 => exact evalKKR_lt_binom hrest (by omega) hstep
      have htail_lym : (r1 - 1) * evalKKR rest ≤ (a - r1 + 1) * shadowKKR rest := by
        cases rest with
        | nil => simp [evalKKR, shadowKKR]
        | cons hd tl =>
          cases hd with
          | mk a2 r2 =>
            have htl_le : evalKKR ((a2, r2) :: tl) ≤ binom (a - 1) (r1 - 1) := by
              have hmono : binom a1 (r1 - 1) ≤ binom (a - 1) (r1 - 1) :=
                binom_mono_left (by omega) (r1 - 1)
              omega
            have ih := kkr_lym (a := a - 1) (r := r1 - 1) hrest (by omega) htl_le
            have hsub : (a - 1) - (r1 - 1) + 1 = a - r1 + 1 := by omega
            simpa [hsub] using ih
      simp [evalKKR, shadowKKR]
      have hmul_split : r1 * (binom a1 r1 + evalKKR rest)
          = r1 * binom a1 r1 + (r1 - 1) * evalKKR rest + evalKKR rest := by
        have hr_eq : r1 = (r1 - 1) + 1 := by omega
        rw [Nat.mul_add]
        conv => lhs; rhs; rw [hr_eq, Nat.succ_mul]
        omega
      rw [hmul_split, hrat, Nat.mul_add]
      have hcoef : (a1 - r1 + 1) * binom a1 (r1 - 1) + binom a1 (r1 - 1)
          ≤ (a - r1 + 1) * binom a1 (r1 - 1) := by
        have hstep' : (a1 - r1 + 1) * binom a1 (r1 - 1) + binom a1 (r1 - 1)
            = (a1 - r1 + 2) * binom a1 (r1 - 1) := by
          exact (Nat.succ_mul (a1 - r1 + 1) (binom a1 (r1 - 1))).symm
        rw [hstep']
        exact Nat.mul_le_mul_right _ (by omega)
      omega

/-! ### Section 4: Pairing Recursion and Offset Telescoping -/

structure PairState where
  offsets : List Nat
  D : Nat

def expandOne (u target : Nat) : List Nat :=
  if u < target then
    List.range (target - u) |>.map (fun t => u + 1 + t)
  else
    []

theorem expandOne_length (u target : Nat) (h : u < target) :
    (expandOne u target).length = target - u := by
  simp [expandOne, h, List.length_map, List.length_range]

def expandList (D : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | u :: rest, q => expandOne u (D + q) ++ expandList D rest (q + 1)

def pairStep (st : PairState) : PairState :=
  { offsets := expandList st.D st.offsets 0
    D := st.D + st.offsets.length + 1 }

theorem expandList_length_ge (D : Nat) : ∀ (us : List Nat) (q : Nat),
    (∀ u ∈ us, u < D) →
    2 * (expandList D us q).length ≥ us.length * (2 * q + us.length + 1)
  | [], _, _ => by simp [expandList]
  | u :: rest, q, hlt => by
    simp [expandList]
    have hu : u < D := hlt u (List.Mem.head rest)
    have hlen1 : (expandOne u (D + q)).length = D + q - u :=
      expandOne_length u (D + q) (by omega)
    have hge1 : D + q - u ≥ q + 1 := by omega
    have ih := expandList_length_ge D rest (q + 1) (fun x hx => hlt x (List.Mem.tail u hx))
    have hmul : (rest.length + 1) * (2 * q + (rest.length + 1) + 1)
        = 2 * (q + 1) + rest.length * (2 * (q + 1) + rest.length + 1) := by
      have h1 : 2 * q + (rest.length + 1) + 1 = (2 * q + 2) + rest.length := by omega
      have h2 : 2 * (q + 1) + rest.length + 1 = (2 * q + 2) + rest.length + 1 := by omega
      have h3 : 2 * (q + 1) = 2 * q + 2 := by omega
      rw [h1, h2, h3, Nat.succ_mul]
      rw [Nat.mul_succ rest.length (2 * q + 2 + rest.length)]
      omega
    omega

/-- Doubly-exponential growth bound from Lemma 1: `2 * T_{s,j+1} ≥ T_{s,j} * (T_{s,j} + 1)`. -/
theorem pairStep_length_doubly_exp (st : PairState) (hlt : ∀ u ∈ st.offsets, u < st.D) :
    2 * (pairStep st).offsets.length ≥ st.offsets.length * (st.offsets.length + 1) := by
  have h := expandList_length_ge st.D st.offsets 0 hlt
  simpa [pairStep] using h

theorem expandOne_mem_lt {u target x : Nat} (hx : x ∈ expandOne u target) :
    x < target + 1 := by
  unfold expandOne at hx
  split at hx
  · simp [List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    omega
  · simp at hx

theorem expandList_mem_lt (D : Nat) : ∀ (us : List Nat) (q x : Nat),
    x ∈ expandList D us q → x < D + q + us.length + 1
  | [], _, _, hx => by simp [expandList] at hx
  | _ :: rest, q, x, hx => by
    simp [expandList, List.mem_append] at hx
    cases hx with
    | inl h1 =>
      have := expandOne_mem_lt h1
      simp [List.length_cons]
      omega
    | inr h2 =>
      have := expandList_mem_lt D rest (q + 1) x h2
      simp [List.length_cons]
      omega

theorem pairStep_offsets_lt_D (st : PairState) :
    ∀ x ∈ (pairStep st).offsets, x < (pairStep st).D := by
  intro x hx
  have h := expandList_mem_lt st.D st.offsets 0 x hx
  simpa [pairStep] using h

def sumOffsets (n r : Nat) : List Nat → Nat
  | [] => 0
  | u :: rest => binom (n - u) r + sumOffsets n r rest

theorem sumOffsets_append (n r : Nat) (xs ys : List Nat) :
    sumOffsets n r (xs ++ ys) = sumOffsets n r xs + sumOffsets n r ys := by
  induction xs with
  | nil => simp [sumOffsets]
  | cons u rest ih => simp [sumOffsets, ih]; omega

theorem sumOffsets_expandOne (n r u target : Nat) (h1 : u < target) :
    sumOffsets n r (expandOne u target)
      = sumRange (target - u) (fun t => binom (n - (u + 1 + t)) r) := by
  simp [expandOne, h1]
  have aux : ∀ (k : Nat),
      sumOffsets n r ((List.range k).map (fun t => u + 1 + t))
        = sumRange k (fun t => binom (n - (u + 1 + t)) r) := by
    intro k
    induction k with
    | zero => simp [List.range_zero, sumOffsets, sumRange]
    | succ k ih =>
      rw [List.range_succ, List.map_append, sumOffsets_append, ih]
      simp [sumOffsets, sumRange]
  exact aux (target - u)

/-- Exact Lemma 1 conservation identity at each pairing step. -/
theorem pairStep_sum_conservation (n r D : Nat) : ∀ (us : List Nat) (q : Nat),
    (∀ u ∈ us, u < D) → D + q + us.length ≤ n →
    sumOffsets n (r + 1) us
      = sumRange us.length (fun t => binom (n - (D + q + t)) (r + 1))
        + sumOffsets n r (expandList D us q)
  | [], _, _, _ => by simp [sumOffsets, sumRange, expandList]
  | u :: rest, q, hlt, hbound => by
    simp [sumOffsets, expandList, sumOffsets_append]
    have hu : u < D := hlt u (List.Mem.head rest)
    have htarget : D + q ≤ n := by simp [List.length_cons] at hbound; omega
    have hexp := sumOffsets_expandOne n r u (D + q) (by omega)
    rw [hexp]
    have hdiff := binom_diff_telescope n r u (D + q - u) (by omega)
    have hsub : u + (D + q - u) = D + q := by omega
    rw [hsub] at hdiff
    have ih := pairStep_sum_conservation n r D rest (q + 1)
      (fun x hx => hlt x (List.Mem.tail u hx))
      (by simp [List.length_cons] at hbound; omega)
    have hsum_shift :
        sumRange (rest.length + 1) (fun t => binom (n - (D + q + t)) (r + 1))
          = binom (n - (D + q)) (r + 1)
            + sumRange rest.length (fun t => binom (n - (D + (q + 1) + t)) (r + 1)) := by
      have aux : ∀ (k : Nat) (f : Nat → Nat),
          sumRange (k + 1) f = f 0 + sumRange k (fun t => f (t + 1)) := by
        intro k f
        induction k with
        | zero => simp [sumRange]
        | succ k ihk =>
          change sumRange (k + 1) f + f (k + 1) = f 0 + (sumRange k (fun t => f (t + 1)) + f (k + 1))
          rw [ihk]
          omega
      rw [aux]
      simp
      have heq_sum :
          sumRange rest.length (fun t => binom (n - (D + q + (t + 1))) (r + 1))
            = sumRange rest.length (fun t => binom (n - (D + (q + 1) + t)) (r + 1)) := by
        apply sumRange_congr
        intro t _
        have : D + q + (t + 1) = D + (q + 1) + t := by omega
        rw [this]
      rw [heq_sum]
    rw [hsum_shift]
    omega

def iterPair (st : PairState) : Nat → PairState
  | 0 => st
  | j + 1 => pairStep (iterPair st j)

def totalTerms (st : PairState) : Nat → Nat
  | 0 => 0
  | j + 1 => totalTerms st j + (iterPair st j).offsets.length

theorem iterPair_D_telescope (st : PairState) : ∀ j : Nat,
    (iterPair st j).D = st.D + j + totalTerms st j
  | 0 => by simp [iterPair, totalTerms]
  | j + 1 => by
    simp [iterPair, pairStep, totalTerms]
    rw [iterPair_D_telescope st j]
    omega

/-- Exact offset identity (Lemma 2(c)) giving `b_s - r'_s = s` identically for all `s, m, n`. -/
theorem offset_identity (s m n : Nat) (hsm : s < m) :
    let st0 : PairState := { offsets := [0], D := s + 1 }
    let j := m - 1 - s
    let p_s := totalTerms st0 (j + 1)
    let last_off := (iterPair st0 j).D + (iterPair st0 j).offsets.length - 1
    last_off = m + p_s - 1 ∧
    (m + s + p_s ≤ n → (n - m - p_s) - (n - m - s - p_s) = s) := by
  intro st0 j p_s last_off
  have hD := iterPair_D_telescope st0 j
  have hp : p_s = totalTerms st0 j + (iterPair st0 j).offsets.length := rfl
  constructor
  · simp [last_off, st0, hD, hp]
    omega
  · intro hn
    omega

/-! ### Section 5: Shift Correspondence Underlying `R_0 ≡ 0` -/

def shiftState (st : PairState) : PairState :=
  { offsets := st.offsets.map (· + 1)
    D := st.D + 1 }

theorem expandOne_shift (u target : Nat) :
    expandOne (u + 1) (target + 1) = (expandOne u target).map (· + 1) := by
  unfold expandOne
  by_cases h : u < target
  · have h' : u + 1 < target + 1 := by omega
    simp [h, h', List.map_map]
    intro a _
    omega
  · have h' : ¬ (u + 1 < target + 1) := by omega
    simp [h, h']

theorem expandList_shift (D : Nat) : ∀ (us : List Nat) (q : Nat),
    expandList (D + 1) (us.map (· + 1)) q = (expandList D us q).map (· + 1)
  | [], _ => rfl
  | u :: rest, q => by
    simp [expandList, List.map_append]
    have h1 : D + 1 + q = (D + q) + 1 := by omega
    rw [h1, expandOne_shift]
    rw [expandList_shift D rest (q + 1)]

theorem pairStep_shiftState (st : PairState) :
    pairStep (shiftState st) = shiftState (pairStep st) := by
  simp [pairStep, shiftState, expandList_shift, List.length_map]
  omega

/-- Exact shift identity: for every `j ≥ 0`, state `j + 1` of the `s = 0` pairing
    equals `shiftState` applied to state `j` of the `s = 1` pairing. -/
theorem pairing_s0_eq_shift_s1 : ∀ j : Nat,
    iterPair { offsets := [0], D := 1 } (j + 1)
      = shiftState (iterPair { offsets := [0], D := 2 } j)
  | 0 => by
    simp [iterPair, pairStep, shiftState, expandList, expandOne, List.range_one]
  | j + 1 => by
    rw [iterPair, pairing_s0_eq_shift_s1 j, pairStep_shiftState]
    rfl

theorem pairing_s0_T_eq_s1_T (j : Nat) :
    (iterPair { offsets := [0], D := 1 } (j + 1)).offsets.length
      = (iterPair { offsets := [0], D := 2 } j).offsets.length := by
  rw [pairing_s0_eq_shift_s1 j]
  simp [shiftState, List.length_map]

theorem pairing_s0_D_eq_s1_D_succ (j : Nat) :
    (iterPair { offsets := [0], D := 1 } (j + 1)).D
      = (iterPair { offsets := [0], D := 2 } j).D + 1 := by
  rw [pairing_s0_eq_shift_s1 j]
  simp [shiftState]

/-! ### Section 6: Abstract Complement-Symmetry Reduction (Part 2 from Part 1) -/

/-- Part 2 reduction from Part 1 via Bajnok-Shahriari (2000) Propositions `complement` and `symm`.
    For any `n ≥ 4m + 2`, both odd (`n = 2t + 1`, take `l = t`) and even (`n = 2t`, take
    `l₁ = t - 1` and `l₂ = t`) admit levels in `[2m, (n-1) - m - 1]`, forcing
    `g_n(m, n - m) = Δ_{n-1}(m)`. -/
theorem part2_from_part1
    (m n d : Nat) (hn : 4 * m + 4 ≤ n)
    (g_prev : Nat → Nat) (g_curr : Nat)
    (hpart1 : ∀ l : Nat, 2 * m ≤ l → l ≤ n - m - 2 → g_prev l = d)
    (hcomp : ∀ l : Nat, m ≤ l → 2 * l < n → g_curr ≤ g_prev l)
    (hsymm : ∀ l : Nat, n < 2 * l + 2 → l ≤ n - m - 2 → g_prev l ≤ g_curr) :
    g_curr = d := by
  by_cases hpar : n % 2 = 1
  · let l := n / 2
    have h1 : 2 * m ≤ l := by omega
    have h2 : l ≤ n - m - 2 := by omega
    have h3 : 2 * l < n := by omega
    have h4 : n < 2 * l + 2 := by omega
    have hup : g_curr ≤ d := by
      have := hcomp l (by omega) h3
      rw [hpart1 l h1 h2] at this
      exact this
    have hlo : d ≤ g_curr := by
      have := hsymm l h4 h2
      rw [hpart1 l h1 h2] at this
      exact this
    omega
  · let l1 := n / 2 - 1
    let l2 := n / 2
    have hup : g_curr ≤ d := by
      have := hcomp l1 (by omega) (by omega)
      rw [hpart1 l1 (by omega) (by omega)] at this
      exact this
    have hlo : d ≤ g_curr := by
      have := hsymm l2 (by omega) (by omega)
      rw [hpart1 l2 (by omega) (by omega)] at this
      exact this
    omega

end BajnokShahriari
