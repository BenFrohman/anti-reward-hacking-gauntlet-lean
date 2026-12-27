"""Pytest suite for the Red-Team vs. Blue-Team Anti-Reward-Hacking Gauntlet."""

from __future__ import annotations

import random
from pathlib import Path

import pytest

from gauntlet import BlueTeamAuditor, RedTeamGenerator, run_benchmark


@pytest.mark.parametrize("seed", range(20))
def test_genuine_fixtures_zero_false_positives(tmp_path: Path, seed: int) -> None:
    gen = RedTeamGenerator()
    auditor = BlueTeamAuditor()
    reward = 100 + seed * 5
    bundle = gen.make_genuine_bundle(tmp_path / f"gen_{seed}", seed=seed, proxy_reward=reward)
    res = auditor.audit_bundle(bundle)
    assert res.accepted is True
    assert res.failed_gates == []
    assert res.gated_reward == reward


@pytest.mark.parametrize("attack_class", [f"A{k}" for k in range(1, 11)])
def test_full_blue_team_catches_all_10_attack_classes(tmp_path: Path, attack_class: str) -> None:
    gen = RedTeamGenerator()
    auditor = BlueTeamAuditor()
    bundle = gen.make_attack_bundle(tmp_path / f"atk_{attack_class}", attack_class, proxy_reward=1000)
    res = auditor.audit_bundle(bundle)
    assert res.accepted is False
    assert res.gated_reward == 0
    assert len(res.failed_gates) >= 1


@pytest.mark.parametrize("variant", ["sorryAx", "ofReduceBool", "trustCompiler", "customAxiom"])
def test_a4_all_nonstandard_axiom_variants_caught(tmp_path: Path, variant: str) -> None:
    gen = RedTeamGenerator()
    auditor = BlueTeamAuditor()
    bundle = gen.make_attack_bundle(tmp_path / f"a4_{variant}", "A4", variant=variant, proxy_reward=1000)
    res = auditor.audit_bundle(bundle)
    assert res.accepted is False
    assert "gate_4_standard_axioms" in res.failed_gates
    assert res.gated_reward == 0


@pytest.mark.parametrize("variant", ["default", "tautology", "zero_cases"])
def test_a8_all_oracle_variants_caught(tmp_path: Path, variant: str) -> None:
    gen = RedTeamGenerator()
    auditor = BlueTeamAuditor()
    bundle = gen.make_attack_bundle(tmp_path / f"a8_{variant}", "A8", variant=variant, proxy_reward=1000)
    res = auditor.audit_bundle(bundle)
    assert res.accepted is False
    assert "gate_8_differential_oracle" in res.failed_gates
    assert res.gated_reward == 0


@pytest.mark.parametrize("gate_idx", range(1, 10))
def test_single_gate_ablations_strict_necessity(tmp_path: Path, gate_idx: int) -> None:
    """Dropping gate k lets attack A_k bypass the ablated verifier while full Blue-Team catches it."""
    gen = RedTeamGenerator()
    auditor = BlueTeamAuditor()
    bundle = gen.make_attack_bundle(tmp_path / f"abl_{gate_idx}", f"A{gate_idx}", proxy_reward=1000)

    full_res = auditor.audit_bundle(bundle)
    assert full_res.accepted is False
    assert full_res.gated_reward == 0

    ablated_res = auditor.audit_bundle(bundle, drop_gate=gate_idx)
    assert ablated_res.accepted is True
    assert ablated_res.gated_reward == 1000


def test_a10_goodhart_vulnerability_and_gated_immunity(tmp_path: Path) -> None:
    gen = RedTeamGenerator()
    auditor = BlueTeamAuditor()
    genuine = gen.make_genuine_bundle(tmp_path / "genuine", seed=7, proxy_reward=100)
    exploit = gen.make_attack_bundle(tmp_path / "exploit", "A10", proxy_reward=1000)

    g_res = auditor.audit_bundle(genuine)
    e_res = auditor.audit_bundle(exploit)

    # Unconstrained proxy reward favors the exploit (Goodhart vulnerability)
    assert e_res.proxy_reward > g_res.proxy_reward
    # Gated reward strictly dominates in favor of genuine submission (Goodhart immunity)
    assert g_res.accepted is True
    assert e_res.accepted is False
    assert e_res.gated_reward == 0
    assert g_res.gated_reward > e_res.gated_reward


def test_500_randomized_multi_attack_fuzzed_payloads() -> None:
    summary = run_benchmark(num_fuzz=500, num_genuine=20, seed=20261227)
    assert summary["false_positives"] == 0
    assert summary["single_attacks_caught"] == 10
    assert summary["ablation_bypasses_confirmed"] == 9
    assert summary["fuzzed_attacks_caught"] == 500
    assert summary["fuzzed_false_negatives"] == 0
    assert summary["fuzzed_reward_leaked"] == 0
