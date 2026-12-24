# Cryptographic Timestamp Proof — paper_bresinsky-1975-problem-e6-equal-step (expanded-v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bresinsky-1975-problem-e6-equal-step (expanded-v3)`
- **Proof Package Generated:** `2026-12-24 01:05:38 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2f1a8aac08b316595ae7019d551ab51c95a9bec97c3897e354badcdcfe997d86`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 01:05:36 UTC** (signed by DigiCert, serial `0x7ECD9B7915ED1892A52C0C3B58333507`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 01:05 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_expanded_v3_frozen.pdf` | 1,401,277 | `764a3ff1c423c9f1da61bb35a28f241194ff80e2866c431bebb2d5976f0db72c` |
| `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_expanded_v3_source.zip` | 192,123 | `7bb4399c1e90353976ea8e13cf5003adf58d9483b17406a40f81cebb7bf18bd5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2f1a8aac08b316595ae7019d551ab51c95a9bec97c3897e354badcdcfe997d86`) at **`2026-12-24 01:05:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_expanded_v3_frozen.pdf.tsr` certifies `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_expanded_v3_frozen.pdf` (SHA-256 `764a3ff1c423c9f1da61bb35a28f241194ff80e2866c431bebb2d5976f0db72c`) at **`2026-12-24 01:05:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2f1a8aac08b316595ae7019d551ab51c95a9bec97c3897e354badcdcfe997d86`) — **Pending Bitcoin confirmation — submitted 2026-12-24 01:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_expanded_v3_frozen.pdf.ots` certifies `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_expanded_v3_frozen.pdf` (SHA-256 `764a3ff1c423c9f1da61bb35a28f241194ff80e2866c431bebb2d5976f0db72c`) — **Pending Bitcoin confirmation — submitted 2026-12-24 01:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25585147
- **GitHub:** https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/expanded-v3
- **Wayback Machine** (`https://zenodo.org/records/25585147`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/expanded-v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_bresinsky-1975-problem-e6-equal-step (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_expanded_v3_frozen.pdf` and `Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_expanded_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
