# Cryptographic Timestamp Proof — paper_hopkins-exotic-picard-conjecture (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_hopkins-exotic-picard-conjecture (v3)`
- **Proof Package Generated:** `2026-12-23 10:57:14 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `9418501a9963ccf6575c227b3f71ed1a1a74bdc8838e70e71dd252ea4a26671a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 10:57:12 UTC** (signed by DigiCert, serial `0x488A671FC620A94D3B9D2E549C1141A4`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 10:57 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `hopkins_exotic_picard_v3_frozen.pdf` | 883,359 | `8c3e851e4b243a9712faf0395f37c98d82da90bd024b5804da34a42947578cac` |
| `hopkins_exotic_picard_v3.tex` | 93,158 | `97ac7f5894495608bccd7b4c602d4696af06b5de8976f78161dede80f712de02` |
| `hopkins_exotic_picard_v3_source.zip` | 106,444 | `8afc98ee088902f4029f68669502fb264d47f2675782ce6e90e5160261b56f88` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `9418501a9963ccf6575c227b3f71ed1a1a74bdc8838e70e71dd252ea4a26671a`) at **`2026-12-23 10:57:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `hopkins_exotic_picard_v3_frozen.pdf.tsr` certifies `hopkins_exotic_picard_v3_frozen.pdf` (SHA-256 `8c3e851e4b243a9712faf0395f37c98d82da90bd024b5804da34a42947578cac`) at **`2026-12-23 10:57:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `9418501a9963ccf6575c227b3f71ed1a1a74bdc8838e70e71dd252ea4a26671a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:57 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `hopkins_exotic_picard_v3_frozen.pdf.ots` certifies `hopkins_exotic_picard_v3_frozen.pdf` (SHA-256 `8c3e851e4b243a9712faf0395f37c98d82da90bd024b5804da34a42947578cac`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:57 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25561996
- **GitHub:** https://github.com/david44hello/paper_hopkins-exotic-picard-conjecture/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25561996`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_hopkins-exotic-picard-conjecture/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_hopkins-exotic-picard-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_hopkins-exotic-picard-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `hopkins_exotic_picard_v3_frozen.pdf` and `hopkins_exotic_picard_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
