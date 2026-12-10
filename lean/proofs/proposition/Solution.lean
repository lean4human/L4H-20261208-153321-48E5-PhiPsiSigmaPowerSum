import Target

/-! Proof of the power-sum bound φ(n)^k + ψ(n)^k + σ(n)^k ≥ (n-1)^k + 2(n+1)^k.

With a = φ(n), b = ψ(n), c = σ(n): φ(n) ≤ n - 1, φ(n) + ψ(n) ≥ 2n (expand both
prime-power products), and σ(n) ≥ ψ(n) factor by factor. Setting s = n - 1 - φ(n) ≥ 0,
both b and c are at least n + 1 + s, and the increment (x + s)^k - x^k grows with x ≥ 0. -/

namespace PhiPsiSigmaPowerSumProof

open Finset in
/-- For `0 ≤ a ≤ v` and `0 ≤ s`, the increment `(s + x) ^ k - x ^ k` is larger at `x = v`. -/
theorem pow_increment_mono (a v s : ℝ) (k : ℕ) (ha : 0 ≤ a) (hav : a ≤ v) (hs : 0 ≤ s) :
    (s + a) ^ k - a ^ k ≤ (s + v) ^ k - v ^ k := by
  have e1 := geom_sum₂_mul_add s a k
  have e2 := geom_sum₂_mul_add s v k
  have hsum : (∑ i ∈ range k, (s + a) ^ i * a ^ (k - 1 - i)) ≤
      ∑ i ∈ range k, (s + v) ^ i * v ^ (k - 1 - i) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul
    · exact pow_le_pow_left₀ (by linarith) (by linarith) i
    · exact pow_le_pow_left₀ ha hav _
    · exact pow_nonneg ha _
    · exact pow_nonneg (by linarith) _
  have := mul_le_mul_of_nonneg_right hsum hs
  linarith

/-- The real inequality behind the bound: `a ≤ N - 1` and `b, c ≥ 2N - a`. -/
theorem real_core (a b c N : ℝ) (k : ℕ) (ha : 0 ≤ a) (haN : a ≤ N - 1)
    (hb : 2 * N - a ≤ b) (hc : 2 * N - a ≤ c) :
    (N - 1) ^ k + 2 * (N + 1) ^ k ≤ a ^ k + b ^ k + c ^ k := by
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = N - 1 - a := ⟨_, rfl⟩
  have hs : 0 ≤ s := by linarith
  have hv : 0 ≤ N + 1 := by linarith
  have hb' : (s + (N + 1)) ^ k ≤ b ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
  have hc' : (s + (N + 1)) ^ k ≤ c ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
  have hmono := pow_increment_mono a (N + 1) s k ha (by linarith) hs
  have hvk : (N + 1) ^ k ≤ (s + (N + 1)) ^ k := pow_le_pow_left₀ hv (by linarith) k
  have hN : N - 1 = s + a := by linarith
  rw [hN]
  linarith

/-- If `0 ≤ v i ≤ u i`, then `∏ (u - v) + ∏ (u + v) ≥ 2 ∏ u`. -/
theorem prod_key {ι : Type*} (S : Finset ι) (u v : ι → ℝ) (hv : ∀ i ∈ S, 0 ≤ v i)
    (huv : ∀ i ∈ S, v i ≤ u i) :
    2 * ∏ i ∈ S, u i ≤ ∏ i ∈ S, (u i - v i) + ∏ i ∈ S, (u i + v i) ∧
    ∏ i ∈ S, (u i - v i) ≤ ∏ i ∈ S, (u i + v i) ∧ 0 ≤ ∏ i ∈ S, (u i - v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => norm_num
  | insert j S hj ih =>
    have hv' : ∀ i ∈ S, 0 ≤ v i := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have huv' : ∀ i ∈ S, v i ≤ u i := fun i hi => huv i (Finset.mem_insert_of_mem hi)
    obtain ⟨h1, h2, h3⟩ := ih hv' huv'
    have hvj := hv j (Finset.mem_insert_self j S)
    have huvj := huv j (Finset.mem_insert_self j S)
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ u j)
        (by linarith : 0 ≤ ∏ i ∈ S, (u i - v i) + ∏ i ∈ S, (u i + v i) - 2 * ∏ i ∈ S, u i),
        mul_nonneg hvj (by linarith : 0 ≤ ∏ i ∈ S, (u i + v i) - ∏ i ∈ S, (u i - v i))]
    · exact mul_le_mul (by linarith) h2 h3 (by linarith)
    · exact mul_nonneg (by linarith) h3

end PhiPsiSigmaPowerSumProof

open PhiPsiSigmaPowerSumProof in
theorem wishpool_solution : wishpool_target_prop := by
  intro n hn k hk
  dsimp only
  have hn0 : n ≠ 0 := by omega
  have hprime : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hfac_pos : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := by
    intro p hp
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  have hphi : (Nat.totient n : ℝ) = ∏ p ∈ n.primeFactors,
      ((p : ℝ) ^ (n.factorization p - 1) * p - (p : ℝ) ^ (n.factorization p - 1)) := by
    rw [Nat.totient_eq_prod_factorization hn0, Finsupp.prod, Nat.support_factorization,
      Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have h1 : 1 ≤ p := (hprime p hp).one_le
    simp only [Nat.cast_mul, Nat.cast_pow]
    rw [Nat.cast_sub h1, Nat.cast_one]
    ring
  have hN : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p - 1) * p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [Nat.cast_pow]
    rw [pow_sub_one_mul (hfac_pos p hp)]
  have hpsi : (((n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1)) : ℕ)) : ℝ) =
      ∏ p ∈ n.primeFactors,
        ((p : ℝ) ^ (n.factorization p - 1) * p + (p : ℝ) ^ (n.factorization p - 1)) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p _
    push_cast
    ring
  have key := prod_key n.primeFactors (fun p => (p : ℝ) ^ (n.factorization p - 1) * p)
    (fun p => (p : ℝ) ^ (n.factorization p - 1)) (fun p _ => by positivity)
    (fun p hp => by
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).one_le
      have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (n.factorization p - 1) := by positivity
      nlinarith)
  have hsum : 2 * (n : ℝ) ≤ (Nat.totient n : ℝ) +
      ((n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1)) : ℕ) : ℝ) := by
    rw [hphi, hpsi, hN]
    exact key.1
  have hsig : (n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1))) ≤
      ArithmeticFunction.sigma 1 n := by
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
      ArithmeticFunction.isMultiplicative_sigma hn0, Finsupp.prod, Nat.support_factorization]
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro p hp
    show p ^ (n.factorization p - 1) * (p + 1) ≤ ArithmeticFunction.sigma 1 (p ^ n.factorization p)
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (hprime p hp)]
    obtain ⟨e, he⟩ : ∃ e, n.factorization p = e + 1 := ⟨n.factorization p - 1, by
      have := hfac_pos p hp
      omega⟩
    rw [he, Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_sub_cancel]
    have h1 : p ^ e * (p + 1) = p ^ e + p ^ (e + 1) := by ring
    rw [h1]
    exact Nat.add_le_add_right (Nat.le_add_left _ _) _
  have hphi_lt : (Nat.totient n : ℝ) ≤ n - 1 := by
    have h1 := Nat.totient_lt n (by omega)
    have h2 : Nat.totient n + 1 ≤ n := h1
    have h3 : ((Nat.totient n + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hsig' : (((n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1)) : ℕ)) : ℝ)
      ≤ ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) := by exact_mod_cast hsig
  exact real_core _ _ _ _ k (Nat.cast_nonneg _) hphi_lt (by linarith) (by linarith)
