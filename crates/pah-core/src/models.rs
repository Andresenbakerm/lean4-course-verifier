use chrono::{DateTime, Utc};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Project {
    pub id: String,
    pub name: String,
    pub description: String,
    pub repo_url: String,
    pub local_repo_path: String,
    pub git_sha: String,
    pub docker_image: String,
    /// Optional host directory mounted read-only at `/cache` inside the verifier container
    /// (keep multi-GB Mathlib `.olean` caches on local SSD/NVMe or a read-only `squashfs` image).
    #[serde(default)]
    pub cache_host_path: Option<String>,
    /// Marks standalone solutions forks so batch PR templates warn against
    /// opening PRs against upstream textbook repositories.
    #[serde(default)]
    pub is_solutions_fork: bool,
    /// Optional wall-clock compile budget in milliseconds for kernel verification.
    #[serde(default)]
    pub max_compile_ms: Option<u64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnitStatus {
    Open,
    Leased,
    Verified,
    Merged,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Lease {
    pub contributor: String,
    pub claimed_at: DateTime<Utc>,
    pub expires_at: DateTime<Utc>,
    #[serde(default)]
    pub lease_token: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WorkUnit {
    pub id: String,
    pub project_id: String,
    pub file_path: String,
    pub module_name: String,
    pub declaration_name: String,
    pub full_name: String,
    pub signature: String,
    pub signature_sha256: String,
    pub doc_comment: Option<String>,
    pub line_start: usize,
    pub line_end: usize,
    pub original_source: String,
    pub difficulty_points: u32,
    pub status: UnitStatus,
    pub lease: Option<Lease>,
    pub verified_by: Option<String>,
    pub verified_at: Option<DateTime<Utc>>,
    pub verified_proof: Option<String>,
    pub proof_lines: Option<usize>,
    pub needs_golfing: bool,
    pub verification_mode: Option<VerificationMode>,
    pub backend_tag: Option<String>,
    #[serde(default)]
    pub verified_axioms: Vec<String>,
    #[serde(default)]
    pub merged_at: Option<DateTime<Utc>>,
    #[serde(default)]
    pub merged_pr_url: Option<String>,
    #[serde(default)]
    pub human_reviewer: Option<String>,
    #[serde(default)]
    pub compile_duration_ms: Option<u64>,
    #[serde(default)]
    pub is_trivial: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VerificationMode {
    DockerKernel,
    LocalLake,
    PrecheckOnly,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerificationReport {
    pub passed: bool,
    pub mode: VerificationMode,
    pub signature_matched: bool,
    pub axioms_used: Vec<String>,
    pub forbidden_axioms: Vec<String>,
    pub compiler_output: String,
    pub duration_ms: u64,
    pub error_summary: Option<String>,
    #[serde(default)]
    pub compile_budget_exceeded: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ClaimRequest {
    pub contributor: String,
    pub project_id: Option<String>,
    pub lease_minutes: Option<i64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ClaimResponse {
    pub unit: WorkUnit,
    pub project: Project,
    pub task_markdown: String,
    #[serde(default)]
    pub lease_token: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SubmitRequest {
    pub contributor: String,
    pub candidate_source: String,
    pub backend_tag: Option<String>,
    #[serde(default)]
    pub lease_token: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReleaseRequest {
    #[serde(default)]
    pub lease_token: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SubmitResponse {
    pub unit_id: String,
    pub full_name: String,
    pub status: UnitStatus,
    pub report: VerificationReport,
    pub points_awarded: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MergeRequest {
    pub human_reviewer: String,
    pub pr_url: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProjectSummary {
    pub project: Project,
    pub total_units: usize,
    pub open_units: usize,
    pub leased_units: usize,
    pub verified_units: usize,
    #[serde(default)]
    pub merged_units: usize,
    pub progress_pct: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeaderboardEntry {
    pub contributor: String,
    #[serde(default)]
    pub merged_count: usize,
    pub verified_count: usize,
    pub points: u32,
    pub last_verified_at: Option<DateTime<Utc>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModelLeaderboardEntry {
    pub model: String,
    #[serde(default)]
    pub merged_count: usize,
    pub verified_count: usize,
    pub points: u32,
    pub avg_proof_lines: f64,
    #[serde(default)]
    pub avg_compile_ms: u64,
    pub needs_golfing_count: usize,
    pub last_verified_at: Option<DateTime<Utc>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifiedFeedItem {
    pub unit_id: String,
    pub project_id: String,
    pub full_name: String,
    pub file_path: String,
    pub contributor: String,
    pub verified_at: DateTime<Utc>,
    pub points: u32,
    pub proof_lines: usize,
    pub needs_golfing: bool,
    pub verification_mode: VerificationMode,
    pub backend_tag: Option<String>,
    #[serde(default)]
    pub axioms_used: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DashboardSnapshot {
    pub verifier_mode: VerificationMode,
    pub projects: Vec<ProjectSummary>,
    pub units: Vec<WorkUnit>,
    pub leaderboard: Vec<LeaderboardEntry>,
    #[serde(default)]
    pub model_leaderboard: Vec<ModelLeaderboardEntry>,
    pub recent_verified: Vec<VerifiedFeedItem>,
}
